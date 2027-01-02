import PvsNP.WidthThreeSlots

/-! Exact width and polynomial bit-size bounds for the rectangular
OR-chain reduction, including all fresh wire indices. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open ExtendedResolution.Trace (paddedConstraints padded_length padded_bounded)
open PvsNP.CircuitCNF (WellFormed)
open ResolutionProof.Trace (Shape original)
open PolyBounds

theorem block_formula_length (a : Nat) (ls : Slots) :
    (blockFormula a ls).length=4*(ls.length+1)+1 := by
  simp [blockFormula,padded_length,block_gates_length]

theorem rows_formula_length (a q : Nat) (rows : SlotRows)
    (h : ∀ ls∈rows,ls.length=q) :
    (reduceRows a rows).length=(4*(q+1)+1)*rows.length := by
  induction rows generalizing a with
  | nil => rfl
  | cons ls rows ih =>
    have eq := h ls (by simp)
    simp only [reduceRows,List.length_append,block_formula_length,eq,List.length_cons]
    rw [Nat.mul_succ (4*(q+1)+1) rows.length,ih (a := a+q+1) (fun ls hl => h ls (by simp [hl]))]
    omega

theorem reduced_bounded {n a q : Nat} {rows : SlotRows}
    (le : n≤a) (bd : BooleanPolynomial.Bounded n (clausesOf rows))
    (size : ∀ ls∈rows,ls.length=q) :
    BooleanPolynomial.Bounded (a+(q+1)*rows.length) (reduceRows a rows) := by
  induction rows generalizing a with
  | nil => simp [reduceRows,BooleanPolynomial.Bounded]
  | cons ls rows ih =>
    have head : ∀ l,some l∈ls→l.index<n := by
      intro l hl
      apply bd (ls.filterMap id) (by simp [clausesOf]) l
      exact List.mem_filterMap.mpr ⟨some l,hl,rfl⟩
    have tail : BooleanPolynomial.Bounded n (clausesOf rows) :=
      fun c hc l hl => bd c (by simp [clausesOf] at hc ⊢; exact Or.inr hc) l hl
    have len := size ls (by simp)
    have wf := block_gates_wf le head
    have fit := padded_bounded (f := []) (by simp [BooleanPolynomial.Bounded]) wf
    simp only [List.nil_append,block_gates_length,len,←Nat.add_assoc] at fit
    have rest := ih (a := a+q+1) (by omega) tail (fun t ht => size t (by simp [ht]))
    intro c hc l hl
    rcases List.mem_append.mp hc with h|h
    · rcases List.mem_append.mp h with h|h
      · have lt := fit c h l hl
        rw [List.length_cons,Nat.mul_succ]
        omega
      · simp at h
        subst c
        simp at hl
        subst l
        change a+ls.length<a+(q+1)*(ls::rows).length
        rw [len,List.length_cons,Nat.mul_succ]
        omega
    · have lt : l.index<a+q+1+(q+1)*rows.length := rest c (by simpa [len] using h) l hl
      rw [List.length_cons,Nat.mul_succ]
      omega

theorem row_sizes (s : Shape) (p : Bits) : ∀ ls∈readRows s p,ls.length=s.q := by
  intro ls h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact read_slots_length _ _ _

theorem transformed_length (n : Nat) (s : Shape) (p : Bits) :
    (transformed n s p).length=(4*(s.q+1)+1)*s.m := by
  unfold transformed
  rw [rows_formula_length n s.q _ (row_sizes s p),read_rows_length]

theorem transformed_bounded {n : Nat} {s : Shape} {p : Bits}
    (bd : BooleanPolynomial.Bounded n (original s p)) :
    BooleanPolynomial.Bounded (n+(s.q+1)*s.m) (transformed n s p) := by
  rw [←read_rows_clauses s p] at bd
  have h := reduced_bounded (Nat.le_refl n) bd (row_sizes s p)
  simpa only [transformed,read_rows_length] using h

theorem width_literals {f : Formula} (width : ∀ c∈f,c.length≤3) :
    literalCount f≤3*f.length := by
  induction f with
  | nil => exact Nat.zero_le _
  | cons c f ih =>
    have a := width c (by simp)
    have b := ih (fun d hd => width d (by simp [hd]))
    simp only [literalCount,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ] at b ⊢
    omega

def widthCap (n : Nat) : Nat :=
  let vars := n+(n+1)*n
  let clauses := (4*(n+1)+1)*n
  (2*vars+4)*(3*clauses)+clauses

theorem width_cap_poly : Poly widthCap := by
  have v := add identity (mul (add identity (const 1)) identity)
  have c := mul (add (mul (const 4) (add identity (const 1))) (const 1)) identity
  exact add (mul (add (mul (const 2) v) (const 4)) (mul (const 3) c)) c

theorem transformed_code_bound {n : Nat} {s : Shape} {p : Bits}
    (qn : s.q≤n) (mn : s.m≤n) (bd : BooleanPolynomial.Bounded n (original s p)) :
    (formulaCode (transformed n s p)).length≤widthCap n := by
  have fit := transformed_bounded bd
  have h := formula_length_le (transformed n s p) (n+(s.q+1)*s.m) (fun l hl => by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (fit c hc l hm))
  have width := reduced_width n (readRows s p)
  have lits := width_literals width
  have len := transformed_length n s p
  have a : n+(s.q+1)*s.m≤n+(n+1)*n :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right qn 1) mn) n
  have b : (4*(s.q+1)+1)*s.m≤(4*(n+1)+1)*n :=
    Nat.mul_le_mul (by omega) mn
  have c : literalCount (transformed n s p)≤3*((4*(n+1)+1)*n) := by
    change literalCount (transformed n s p)≤3*(transformed n s p).length at lits
    rw [len] at lits
    exact Nat.le_trans lits (Nat.mul_le_mul_left 3 b)
  have d := Nat.mul_le_mul (show 2*(n+(s.q+1)*s.m)+4≤2*(n+(n+1)*n)+4 by omega) c
  change (formulaCode (transformed n s p)).length≤
    (2*(n+(n+1)*n)+4)*(3*((4*(n+1)+1)*n))+(4*(n+1)+1)*n
  omega

end PvsNP.CNF.WidthThree
