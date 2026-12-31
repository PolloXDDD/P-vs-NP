import PvsNP.RankElimination

/-! Structural size bounds. The binary-bucket theorem guarantees
two terms without enumerating any assignments of the boundary. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube
open VariableElimination (has strip)
open DecisionDiagram.Branching.CoverTable.Signed (sum_const)

theorem insert_length (p : Int) (t : Term) (s : Sum) :
    (insert p t s).length≤s.length+1 := by
  induction s with
  | nil => simp [insert]
  | cons u us ih =>
    unfold insert
    split <;> simp only [List.length_cons] <;> omega

theorem consolidate_length (p : Int) (s : Sum) :
    (consolidate p s).length≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have h := insert_length p t (consolidate p ts)
    simp only [consolidate,List.length_cons]
    omega

theorem compact_length (p : Int) (s : Sum) : (compact p s).length≤s.length :=
  Nat.le_trans (List.length_filter_le ..) (consolidate_length p s)

theorem add_length (p : Int) (s t : Sum) :
    (add p s t).length≤s.length+t.length := by
  simpa [add] using compact_length p (s++t)

theorem raw_mul_length (p : Int) (s t : Sum) :
    (rawMul p s t).length=s.length*t.length := by
  simp [rawMul,List.length_flatMap,sum_const]

theorem mul_length (p : Int) (s t : Sum) : (mul p s t).length≤s.length*t.length := by
  unfold mul
  rw [←raw_mul_length p s t]
  exact compact_length p _

theorem one_length (p : Int) : (one p).length≤1 := compact_length p _

theorem encode_length (p : Int) (c : Clause) : (encodeClause p c).length≤2 := by
  cases c with
  | nil => simp [encodeClause]
  | cons l cs =>
    cases cs with
    | nil => exact Nat.le_trans (compact_length p _) (by simp)
    | cons u cs => exact compact_length p _

theorem encode_short_length (p : Int) (c : Clause) (h : c.length≤1) :
    (encodeClause p c).length≤1 := by
  cases c with
  | nil => simp [encodeClause]
  | cons l cs =>
    cases cs with
    | nil => exact compact_length p _
    | cons u cs => simp at h

theorem strip_short {x : Nat} {c : Clause}
    (h : c.length≤2) (occ : ∃ l∈c,l.index=x) : (strip x c).length≤1 := by
  have le := List.length_filter_le (fun l : Literal => l.index != x) c
  have ne : (strip x c).length≠c.length := by
    intro eq
    obtain ⟨l,hl,ex⟩ := occ
    have all := List.length_filter_eq_length_iff.mp eq
    have yes := all l hl
    simp [ex] at yes
  unfold strip at ne ⊢
  omega

theorem condition_binary_length (p : Int) (x : Nat) (b : Bool) (c : Clause)
    (h : c.length≤2) (occ : (has x false c || has x true c)=true) :
    (conditionClause p x b c).length≤1 := by
  unfold conditionClause
  split
  · exact one_length p
  · apply encode_short_length
    apply strip_short h
    rcases Bool.or_eq_true_iff.mp occ with hf | ht
    · obtain ⟨l,hl,eq,_⟩ := (VariableElimination.has_exact x false c).mp hf
      exact ⟨l,hl,eq⟩
    · obtain ⟨l,hl,eq,_⟩ := (VariableElimination.has_exact x true c).mp ht
      exact ⟨l,hl,eq⟩

theorem branch_length (p : Int) (x : Nat) (b : Bool) (fs : List Factor) :
    (branch p x b fs).length≤(fs.map fun t => (condition p x b t).length).prod := by
  induction fs with
  | nil => exact one_length p
  | cons t ts ih =>
    simp only [branch,List.map_cons,List.prod_cons]
    split
    · simp
    · exact Nat.le_trans (mul_length p _ _) (Nat.mul_le_mul_left _ ih)

theorem product_lengths_le_one (xs : List Nat) (h : ∀ i∈xs,i≤1) : xs.prod≤1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa using Nat.mul_le_mul (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem branch_binary_length (p : Int) (x : Nat) (b : Bool) (fs : List Factor)
    (h : ∀ t∈fs, ∃ c : Clause,t=.clause c ∧ c.length≤2 ∧ t.uses x=true) :
    (branch p x b fs).length≤1 := by
  apply Nat.le_trans (branch_length p x b fs)
  apply product_lengths_le_one
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  obtain ⟨c,rfl,hc,hu⟩ := h t ht
  exact condition_binary_length p x b c hc hu

theorem binary_projection_two_terms (p : Int) (x : Nat) (fs : List Factor)
    (h : ∀ t∈fs, ∃ c : Clause,t=.clause c ∧ c.length≤2 ∧ t.uses x=true) :
    (project p x fs).length≤2 := by
  have b := add_length p (branch p x false fs) (branch p x true fs)
  have l := branch_binary_length p x false fs h
  have r := branch_binary_length p x true fs h
  unfold project
  omega

theorem first_binary_projection (p : Int) (x : Nat) (f : Formula)
    (h : ∀ c∈f,c.length≤2) :
    (project p x (bucket x (compile f))).length≤2 := by
  apply binary_projection_two_terms
  intro t ht
  obtain ⟨hm,hu⟩ := List.mem_filter.mp ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  exact ⟨c,rfl,h c hc,hu⟩

theorem restrict_raw_length (x : Nat) (b : Bool) (s : Sum) :
    (restrictRaw x b s).length≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    unfold restrictRaw
    split <;> simp only [List.length_cons] <;> omega

theorem restrict_length (p : Int) (x : Nat) (b : Bool) (s : Sum) :
    (restrict p x b s).length≤s.length :=
  Nat.le_trans (compact_length p _) (restrict_raw_length x b s)

end PvsNP.CNF.RankCube
