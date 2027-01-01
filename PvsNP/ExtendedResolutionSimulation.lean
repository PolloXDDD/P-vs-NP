import PvsNP.ExtendedResolutionCode

/-! Compose a source certificate's actual extension definitions with
the bounded-row degree-three simulation. All gates belong to one
conservative ordered extension of the original formula. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open BooleanPolynomial (Bounded Poly)
open BooleanPolynomial.Calculus
open BooleanPolynomial.Calculus.Closure

theorem extended_width {n : Nat} {f : Formula} {p : Certificate}
    (width : ∀ c∈f,c.length≤3) : ∀ c∈p.extended n f,c.length≤3 := by
  intro c hc
  exact (List.mem_append.mp hc).elim (width c) (constraints_width n p.gates c)

theorem combined_constraints (n : Nat) (f : Formula) (p : Certificate) (hs : List Gate) :
    f++constraints n (p.gates++hs)=
      p.extended n f++constraints (n+p.gates.length) hs := by
  rw [constraints_append,Certificate.extended,List.append_assoc]

/-- A supplied extended-resolution refutation is simulated at degree
three. The final gates are the original declarations followed by new
clause-circuit definitions, not independent additional axioms. -/
theorem simulate {f : Formula} {p : Certificate}
    (width : ∀ c∈f,c.length≤3) (checked : verify f p=true) :
    let n := (formulaCode f).length
    let h := n+p.gates.length
    ∃ t,compileNormalized h (p.extended n f) p.steps=some t ∧
      t.Valid h ∧ WellFormed n (p.gates++t.gates) ∧
      t.gates.length≤(1+4*h)*(p.extended n f).length+(6+20*h)*p.steps.length ∧
      (let m := t.next h
       let F := f++constraints n (p.gates++t.gates)
       let B := (m+1)^3
       let T := (B+1)*(B+3)
       ∃ proof rows,BooleanPolynomial.Calculus.verify m 3 F proof=true ∧
         replay m 3 F proof []=some rows ∧ proof.length≤T ∧ sparseSize rows≤B*T ∧
         (rowsCode rows).length≤((m+1)*B+1)*T) := by
  let n := (formulaCode f).length
  let h := n+p.gates.length
  obtain ⟨valid,res⟩ := verify_exact.mp checked
  have wf : WellFormed n p.gates := records_well_formed valid
  have bd : Bounded n f := fun c hc l hl => lit_lt_formula hc hl
  have fit : Bounded h (p.extended n f) := extension_cnf_bounded bd wf (Nat.le_refl _)
  obtain ⟨t,ok,tv,cost,proof⟩ := compile_normalized_polynomial fit (extended_width width) res
  refine ⟨t,ok,tv,wf_append wf tv.wellFormed,cost,?_⟩
  rw [combined_constraints]
  exact proof

theorem extended_clause_count (n : Nat) (f : Formula) (p : Certificate) :
    (p.extended n f).length≤f.length+4*p.records.length := by
  have h := PvsNP.CircuitCNF.constraints_clauses n p.gates
  simpa [Certificate.extended,Certificate.gates] using Nat.add_le_add_left h f.length

theorem combined_dimension (n : Nat) (p : Certificate) (t : NamedState) :
    t.next (n+p.gates.length)=n+(p.gates++t.gates).length := by
  simp [NamedState.next,Nat.add_assoc]

/-- Resource accounting in the actual original CNF bits and source
certificate bits, including the source declarations themselves. -/
theorem word_dimension {f : Formula} {w : Bits} {p : Certificate} {t : NamedState}
    (decoded : decode w=some p)
    (compiled : compileNormalized ((formulaCode f).length+p.gates.length)
      (p.extended (formulaCode f).length f) p.steps=some t) :
    let N := (formulaCode f).length
    let W := w.length
    let H := N+W
    t.next (N+p.gates.length)≤H+(1+4*H)*(N+4*W)+(6+20*H)*W := by
  let N := (formulaCode f).length
  let W := w.length
  let H := N+W
  have sizes := decoded_length decoded
  have gl : p.gates.length=p.records.length := by simp [Certificate.gates]
  have h : N+p.gates.length≤H := by dsimp [H,W]; omega
  have cl : (p.extended N f).length≤N+4*W := by
    have b := extended_clause_count N f p
    have c := ResolutionProof.clause_count_encoded f
    dsimp [N,W] at *
    omega
  have sl : p.steps.length≤W := by dsimp [W]; omega
  have g := (compile_normalized_gate_bound compiled).2
  have a := Nat.mul_le_mul (show 1+4*(N+p.gates.length)≤1+4*H by omega) cl
  have b := Nat.mul_le_mul (show 6+20*(N+p.gates.length)≤6+20*H by omega) sl
  change t.gates.length≤(1+4*(N+p.gates.length))*(p.extended N f).length+
    (6+20*(N+p.gates.length))*p.steps.length at g
  change t.next (N+p.gates.length)≤_
  unfold NamedState.next
  dsimp [H,W,N] at *
  omega

theorem combined_cnf_size {n : Nat} {f : Formula} {gs : List Gate}
    (bd : Bounded n f) (wf : WellFormed n gs) :
    (formulaCode (f++constraints n gs)).length≤
      (2*(n+gs.length)+4)*(literalCount f+12*gs.length)+f.length+4*gs.length := by
  have fit : Bounded (n+gs.length) (f++constraints n gs) := extension_cnf_bounded bd wf (Nat.le_refl _)
  have h := formula_length_le (f++constraints n gs) (n+gs.length) (fun l hl => by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (fit c hc l hm))
  rw [literal_count_append,List.length_append] at h
  have lc := PvsNP.CircuitCNF.constraints_literals n gs
  have cc := PvsNP.CircuitCNF.constraints_clauses n gs
  have mul := Nat.mul_le_mul_left (2*(n+gs.length)+4) (Nat.add_le_add_left lc (literalCount f))
  omega

/-- Complete encoded-word statement. The resulting CNF is conservative
over f, and the bounds count actual explicit proof rows, not just
some number assigned to an abstract proof predicate. -/
theorem simulate_word_resources {f : Formula} {w : Bits}
    (width : ∀ c∈f,c.length≤3) (ok : verifyWord f w=true) :
    let N := (formulaCode f).length
    let W := w.length
    let H := N+W
    ∃ gs : List Gate,WellFormed N gs ∧
      (Satisfiable (f++constraints N gs) ↔ Satisfiable f) ∧
      (let m := N+gs.length
       let F := f++constraints N gs
       let B := (m+1)^3
       let T := (B+1)*(B+3)
       m≤H+(1+4*H)*(N+4*W)+(6+20*H)*W ∧
       (formulaCode F).length≤(2*m+4)*(N+12*gs.length)+N+4*gs.length ∧
       ∃ proof rows,BooleanPolynomial.Calculus.verify m 3 F proof=true ∧
         replay m 3 F proof []=some rows ∧ proof.length≤T ∧ sparseSize rows≤B*T ∧
         (rowsCode rows).length≤((m+1)*B+1)*T) := by
  let N := (formulaCode f).length
  cases e : decode w with
  | none => simp [verifyWord,e] at ok
  | some p =>
    have yes : verify f p=true := by simpa [verifyWord,e] using ok
    obtain ⟨t,compiled,_,wf,_,result⟩ := simulate width yes
    let gs := p.gates++t.gates
    have bd : Bounded N f := fun c hc l hl => lit_lt_formula hc hl
    have dim := word_dimension e compiled
    have eq := combined_dimension N p t
    dsimp only at dim result
    rw [eq] at dim result
    have code := combined_cnf_size bd wf
    have lits : literalCount f≤N := by dsimp [N]; rw [formula_length]; omega
    have clauses : f.length≤N := ResolutionProof.clause_count_encoded f
    have a := Nat.mul_le_mul_left (2*(N+gs.length)+4) (Nat.add_le_add_right lits (12*gs.length))
    change (formulaCode (f++constraints N gs)).length≤
      (2*(N+gs.length)+4)*(literalCount f+12*gs.length)+f.length+4*gs.length at code
    refine ⟨gs,wf,extension_conservative bd wf,dim,?_,result⟩
    change (formulaCode (f++constraints N gs)).length≤(2*(N+gs.length)+4)*(N+12*gs.length)+N+4*gs.length
    omega

end PvsNP.CNF.ExtendedResolution
