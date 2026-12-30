import PvsNP.UniversalMasks

/-! An explicit polynomial-size universal representation: each input
variable has a pair of clause-coverage bit vectors, one for false and
one for true. A common choice word must cover every clause. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable
open Residual (satisfies)
open VariableElimination (holds)

abbrev Row := Bits × Bits

def vector (f : Formula) (i : Nat) (b : Bool) : Bits :=
  f.map (fun c => hitAt c i b)

def compile (f : Formula) (order : List Nat) : List Row :=
  order.map fun i => (vector f i false,vector f i true)

def choice (r : Row) (b : Bool) : Bits := if b then r.2 else r.1

def union (a b : Bits) : Bits := List.zipWith (· || ·) a b

def collect (m : Nat) : List Row → Bits → Bits
  | r::rs,b::bs => union (choice r b) (collect m rs bs)
  | _,_ => List.replicate m false

def accepts (m : Nat) (rs : List Row) (bs : Bits) : Bool :=
  (collect m rs bs).all id

theorem vector_length (f : Formula) (i : Nat) (b : Bool) :
    (vector f i b).length=f.length := by simp [vector]

theorem vector_choice (f : Formula) (i : Nat) (b : Bool) :
    choice (vector f i false,vector f i true) b=vector f i b := by
  cases b <;> rfl

theorem choice_length (f : Formula) (i : Nat) (b : Bool) :
    (choice (vector f i false,vector f i true) b).length=f.length := by
  rw [vector_choice,vector_length]

theorem choice_value (f : Formula) (i : Nat) (b : Bool) (j : Fin f.length) :
    (choice (vector f i false,vector f i true) b)[j.val]'(by
      rw [choice_length]; exact j.isLt)=hitAt f[j.val] i b := by
  cases b <;> simp [choice,vector]

theorem collect_length (f : Formula) (order : List Nat) (bs : Bits) :
    (collect f.length (compile f order) bs).length=f.length := by
  induction order generalizing bs with
  | nil => cases bs <;> simp [compile,collect]
  | cons i is ih =>
    cases bs with
    | nil => simp [compile,collect]
    | cons b bs =>
      change (union (choice (vector f i false,vector f i true) b)
        (collect f.length (compile f is) bs)).length=f.length
      rw [vector_choice]
      simp [union,vector_length,ih]

theorem collect_value (f : Formula) (order : List Nat) (a : Nat → Bool)
    (j : Fin f.length) :
    (collect f.length (compile f order) (order.map a))[j.val]'(by
      rw [collect_length]; exact j.isLt)=
      order.any (fun i => hitAt f[j.val] i (a i)) := by
  induction order with
  | nil => simp [compile,collect]
  | cons i is ih =>
    simp only [compile,List.map_cons,collect,union,List.getElem_zipWith,List.any_cons]
    rw [choice_value]
    exact congrArg (Bool.or (hitAt f[j.val] i (a i))) ih

theorem all_collect (f : Formula) (order : List Nat) (a : Nat → Bool) :
    accepts f.length (compile f order) (order.map a)=true ↔
      ∀ j : Fin f.length, order.any (fun i => hitAt f[j.val] i (a i))=true := by
  unfold accepts
  rw [List.all_eq_true]
  constructor
  · intro h j
    have lt : j.val<(collect f.length (compile f order) (order.map a)).length := by
      rw [collect_length]; exact j.isLt
    have e := h _ (List.getElem_mem lt)
    rw [collect_value f order a j] at e
    exact e
  · intro h b hb
    obtain ⟨j,lt,eq⟩ := List.getElem_of_mem hb
    have jl : j<f.length := by simpa [collect_length] using lt
    let k : Fin f.length := ⟨j,jl⟩
    have e := collect_value f order a k
    dsimp [k] at e
    rw [eq] at e
    exact e.trans (h k)

theorem accepts_assignment {f : Formula} {order : List Nat}
    (cover : Covers f order) (a : Nat → Bool) :
    accepts f.length (compile f order) (order.map a)=true ↔ satisfies a f := by
  rw [all_collect]
  have eq (c : Clause) :
      seen c order 0 (order.map a)=order.any (fun i => hitAt c i (a i)) :=
    seen_map c [] order a
  constructor
  · intro h c hc
    obtain ⟨j,lt,e⟩ := List.getElem_of_mem hc
    apply (seen_clause cover hc a).mp
    rw [eq,←e]
    exact h ⟨j,lt⟩
  · intro h j
    rw [←eq]
    exact (seen_clause cover (List.getElem_mem j.isLt) a).mpr (h _ (List.getElem_mem j.isLt))

theorem accepts_matches_universal {f : Formula} {order : List Nat}
    (cover : Covers f order) (nd : order.Nodup)
    {bs : Bits} (len : bs.length=order.length) :
    accepts f.length (compile f order) bs=universal (clauseProgram f order) bs := by
  let a := InterfaceTable.decode order bs
  have eq : order.map a=bs := encode_decode nd len
  rw [←eq]
  exact Bool.eq_iff_iff.mpr ((accepts_assignment cover a).trans (clause_assignment cover a).symm)

def Nonempty (m : Nat) (rs : List Row) : Prop :=
  ∃ bs : Bits, bs.length=rs.length ∧ accepts m rs bs=true

theorem nonempty_correct {f : Formula} {order : List Nat}
    (cover : Covers f order) (nd : order.Nodup) :
    Nonempty f.length (compile f order) ↔ Satisfiable f := by
  rw [←nonempty_cnf cover nd]
  unfold Nonempty NonemptyAt
  apply exists_congr
  intro bs
  have l : (compile f order).length=order.length := List.length_map ..
  rw [l]
  constructor <;> rintro ⟨len,h⟩
  · exact ⟨len,(accepts_matches_universal cover nd len).symm ▸ h⟩
  · exact ⟨len,(accepts_matches_universal cover nd len) ▸ h⟩

/-- Count only the explicitly stored Boolean coordinates, with no
hidden exponential transition relation. A header stores m and n. -/
def payload (rs : List Row) : Bits :=
  rs.flatMap fun r => r.1++r.2

theorem payload_length (f : Formula) (order : List Nat) :
    (payload (compile f order)).length=2*order.length*f.length := by
  induction order with
  | nil => simp [payload,compile]
  | cons i is ih =>
    simp only [payload,compile,List.map_cons,List.flatMap_cons,List.length_append,
      vector_length,List.length_cons]
    change f.length+f.length+(payload (compile f is)).length=_
    rw [ih,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega

def canonicalOrder (f : Formula) : List Nat :=
  List.range (((formulaCode f).length-3)/2)

theorem canonical_covers (f : Formula) : Covers f (canonicalOrder f) := by
  intro c hc l hl
  have b := literal_twice_le_formula hc hl
  apply List.mem_range.mpr
  omega

theorem canonical_nonempty (f : Formula) :
    Nonempty f.length (compile f (canonicalOrder f)) ↔ Satisfiable f :=
  nonempty_correct (canonical_covers f) List.nodup_range

theorem canonical_payload_bound (f : Formula) :
    (payload (compile f (canonicalOrder f))).length≤
      2*(formulaCode f).length*(formulaCode f).length := by
  rw [payload_length]
  have clauses : f.length≤(formulaCode f).length := by
    rw [CNF.formula_length]; omega
  have vars : (canonicalOrder f).length≤(formulaCode f).length := by
    simp [canonicalOrder]
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 vars) clauses

/-- Conservative literal comparisons needed to generate every binary
coordinate; indices and list traversal have additional costs. -/
def comparisonBudget (f : Formula) (order : List Nat) : Nat :=
  2*order.length*literalCount f

theorem canonical_comparison_bound (f : Formula) :
    comparisonBudget f (canonicalOrder f)≤
      2*(formulaCode f).length*(formulaCode f).length := by
  have vars : (canonicalOrder f).length≤(formulaCode f).length := by
    simp [canonicalOrder]
    omega
  have lits : literalCount f≤(formulaCode f).length := by
    rw [CNF.formula_length]; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 vars) lits

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable
