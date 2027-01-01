import PvsNP.BooleanClosureChainBarrier

/-! A semantic walk in the implication graph lifts to numbered
degree-three polynomial-calculus instructions. The graph is supplied
as actual clauses of the original formula, never as new axioms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure

def inputs (f : Formula) : List Step := f.zipIdx.map fun e => .input e.2
def suppliedRows (n : Nat) (f : Formula) : List Poly := f.map fun c => reduce (clauseFalse n c)

theorem replay_inputs_aux {n d : Nat} {f : Formula} {rows : List Poly}
    (cs : List (Clause × Nat)) (refs : ∀ e∈cs,f[e.2]?=some e.1)
    (guards : ∀ e∈cs,(InterfaceTable.clauseScope e.1).length≤d)
    (caps : ∀ e∈cs,degreeOK n d (reduce (clauseFalse n e.1))=true) :
    replay n d f (cs.map fun e => .input e.2) rows=
      some (rows++cs.map fun e => reduce (clauseFalse n e.1)) := by
  induction cs generalizing rows with
  | nil => simp [replay]
  | cons e cs ih =>
    have step := next_input (rows := rows) (refs e (by simp)) (guards e (by simp)) (caps e (by simp))
    simp only [List.map_cons,replay,step]
    change replay n d f (cs.map fun e => .input e.2) (rows++[reduce (clauseFalse n e.1)])=_
    rw [ih (fun e he => refs e (by simp [he])) (fun e he => guards e (by simp [he]))
      (fun e he => caps e (by simp [he])),List.append_assoc]
    rfl

theorem replay_inputs {n d : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f)
    (width : ∀ c∈f,c.length≤d) :
    replay n d f (inputs f) []=some (suppliedRows n f) := by
  have mem (e : Clause × Nat) (he : e∈f.zipIdx) : e.1∈f := List.mem_of_getElem? (zip_refs f e he)
  have guard (e : Clause × Nat) (he : e∈f.zipIdx) : (InterfaceTable.clauseScope e.1).length≤d := by
    have nd := PvsNP.CutRank.nodup_unique (e.1.map Literal.index)
    have inc : (e.1.map Literal.index).eraseDups ⊆ e.1.map Literal.index :=
      fun x hx => List.mem_eraseDups.mp hx
    have len := nd.length_le_of_subset inc
    exact Nat.le_trans (by simpa [InterfaceTable.clauseScope] using len) (width e.1 (mem e he))
  have cap (e : Clause × Nat) (he : e∈f.zipIdx) :
      degreeOK n d (reduce (clauseFalse n e.1))=true :=
    cap_reduce (clause_degree (bd e.1 (mem e he)) (width e.1 (mem e he)))
  unfold inputs suppliedRows
  rw [replay_inputs_aux f.zipIdx (zip_refs f) guard cap,List.nil_append]
  have e : (f.zipIdx.map fun e => reduce (clauseFalse n e.1))=
      f.map (fun c => reduce (clauseFalse n c)) := by
    rw [←List.zipIdx_map_fst 0 f,List.map_map]
    -- rewrite only the occurrence on the right instead of the indexed input twice
    simp [List.zipIdx_map_fst]
  rw [e]

def ContainsInputs (n : Nat) (f : Formula) (rows : List Poly) : Prop :=
  ∀ x y : Literal, implication x y∈f → ∃ (i : Nat) (p : Poly),
    rows[i]?=some p ∧ Represents n p (implication x y)

theorem supplied_contains (n : Nat) (f : Formula) : ContainsInputs n f (suppliedRows n f) := by
  intro x y h
  obtain ⟨i,il,eq⟩ := List.mem_iff_getElem.mp h
  refine ⟨i,reduce (clauseFalse n (implication x y)),?_,represents_reduce ⟨fits_clause_false _ _,fun _ _ => rfl⟩⟩
  unfold suppliedRows
  rw [List.getElem?_map,List.getElem?_eq_getElem il,eq]
  rfl

theorem contains_extend {n : Nat} {f : Formula} {rows tail : List Poly}
    (h : ContainsInputs n f rows) : ContainsInputs n f (rows++tail) := by
  intro x y hxy
  obtain ⟨i,p,ref,rep⟩ := h x y hxy
  exact ⟨i,p,get_append_left ref,rep⟩

/-- Nonempty directed path in the binary-clause implication graph.
The endpoint and every intermediate literal is in range. -/
inductive Walk (n : Nat) (f : Formula) : Literal → Literal → Prop where
  | edge {x y : Literal} : x.index<n → y.index<n → implication x y∈f → Walk n f x y
  | extend {x y z : Literal} : Walk n f x y → z.index<n → implication y z∈f → Walk n f x z

theorem walk_bounds {n : Nat} {f : Formula} {x y : Literal} (w : Walk n f x y) :
    x.index<n ∧ y.index<n := by
  induction w with
  | edge hx hy _ => exact ⟨hx,hy⟩
  | extend _ hz _ ih => exact ⟨ih.1,hz⟩

theorem walk_replay {n : Nat} {f : Formula} {rows : List Poly} {x y : Literal}
    (input : ContainsInputs n f rows) (w : Walk n f x y) :
    ∃ (ss : List Step) (out : List Poly) (i : Nat) (p : Poly),
      replay n 3 f ss rows=some out ∧ out[i]?=some p ∧ Represents n p (implication x y) := by
  induction w with
  | edge hx hy mem =>
    obtain ⟨i,p,ref,rep⟩ := input _ _ mem
    exact ⟨[],rows,i,p,rfl,ref,rep⟩
  | @extend y z w hz mem ih =>
    obtain ⟨ss,out,i,p,run,ref,rep⟩ := ih
    obtain ⟨tail,eq⟩ := replay_prefix run
    have old : ContainsInputs n f out := by rw [eq]; exact contains_extend input
    obtain ⟨j,q,ref',rep'⟩ := old y z mem
    have bd := walk_bounds w
    have step := replay_compose (f := f) ref ref' bd.1 bd.2 hz rep rep'
    let out' := out++[product n p z,product n q (opposite x),derived n p q x z]
    refine ⟨ss++compose i j out.length x z,out',out.length+2,derived n p q x z,?_,?_,?_⟩
    · rw [replay_append,run]
      exact step
    · simp [out']
    · exact (composition_caps bd.1 bd.2 hz rep rep').2.2.2

theorem opposing_walks_certificate {n : Nat} {f : Formula} {x : Literal}
    (bd : BooleanPolynomial.Bounded n f) (width : ∀ c∈f,c.length≤3)
    (left : Walk n f x (opposite x)) (right : Walk n f (opposite x) x) :
    ∃ ss,Calculus.verify n 3 f ss=true := by
  have hx := (walk_bounds left).1
  have init := replay_inputs bd width
  obtain ⟨ls,lr,li,lp,lrn,lref,lrep⟩ := walk_replay (supplied_contains n f) left
  obtain ⟨suffix,eq⟩ := replay_prefix lrn
  have lc : ContainsInputs n f lr := by rw [eq]; exact contains_extend (supplied_contains n f)
  obtain ⟨rs,rr,ri,rp,rrn,rref,rrep⟩ := walk_replay lc right
  obtain ⟨suffix',eq'⟩ := replay_prefix rrn
  have lref' : rr[li]?=some lp := by rw [eq']; exact get_append_left lref
  have final := replay_opposed (f := f) hx lref' rref lrep rrep
  let ss := inputs f++ls++rs++[.add li ri]
  have run : replay n 3 f ss []=some (rr++[constant n 1]) := by
    unfold ss
    rw [replay_append,replay_append,replay_append,init]
    change (replay n 3 f ls (suppliedRows n f) >>= replay n 3 f rs >>= replay n 3 f [.add li ri])=_
    rw [lrn]
    change (replay n 3 f rs lr >>= replay n 3 f [.add li ri])=_
    rw [rrn]
    exact final
  refine ⟨ss,?_⟩
  unfold Calculus.verify
  rw [(Refutation.bounded_check_iff n f).mpr bd,run]
  simp

theorem half_walk {n k off : Nat} {f : Formula} (hk : 2≤k) (bound : off+k<n)
    (sign : Bool) (inc : chainHalf k off sign⊆f) : Walk n f ⟨0,sign⟩ ⟨0,!sign⟩ := by
  have first : Walk n f ⟨0,sign⟩ ⟨off+1,true⟩ :=
    .edge (by simp; omega) (by simp; omega) (inc (by simp [chainHalf]))
  have middle (i : Nat) (hi : i<k) : Walk n f ⟨0,sign⟩ ⟨off+i+1,true⟩ := by
    induction i with
    | zero => simpa using first
    | succ i ih =>
      have il : i<k-1 := by omega
      have e : implication ⟨off+i+1,true⟩ ⟨off+i+2,true⟩∈chainHalf k off sign := by
        apply List.mem_cons.mpr
        exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr il,rfl⟩))
      have next := Walk.extend (ih (by omega)) (z := ⟨off+i+2,true⟩) (by simp; omega) (inc e)
      simpa [Nat.add_assoc] using next
  have last : Walk n f ⟨0,sign⟩ ⟨off+k,true⟩ := by
    have w := middle (k-1) (by omega)
    have eq : off+(k-1)+1=off+k := by omega
    simpa only [eq] using w
  exact .extend last (by simp; omega) (inc (by simp [chainHalf]))

theorem chain_width {k : Nat} : ∀ c∈chain k,c.length≤3 := by
  rw [←cycle_edges_cnf]
  intro c hc
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc
  simp

theorem chain_degree_three {k : Nat} (hk : 2≤k) :
    ∃ ss,Calculus.verify (2*k+1) 3 (chain k) ss=true := by
  have left := half_walk (n := 2*k+1) (f := chain k) hk (off := 0)
    (by omega) true (fun c hc => List.mem_append_left _ hc)
  have right := half_walk (n := 2*k+1) (f := chain k) hk (off := k)
    (by omega) false (fun c hc => List.mem_append_right _ hc)
  exact opposing_walks_certificate (chain_bounded hk) chain_width left right

theorem chain_degree_three_detect {k : Nat} (hk : 2≤k) :
    detect (2*k+1) 3 (chain k)=true := by
  obtain ⟨ss,ok⟩ := chain_degree_three hk
  exact detect_of_verify ok

theorem chain_exact_threshold {k : Nat} (hk : 2≤k) :
    (¬ ∃ ss,Calculus.verify (2*k+1) 2 (chain k) ss=true) ∧
    (∃ ss,Calculus.verify (2*k+1) 3 (chain k) ss=true) :=
  ⟨chain_no_degree_two hk,chain_degree_three hk⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
