import PvsNP.UnaryHubProjection

/-! Weighted unary products, not only Boolean cubes, are separated
across every partition. The composite-modulus triangular obstruction
therefore also applies to their full pointwise indicator sums. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial (Congruent)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def leftKey (pre : List Nat) (s : Key) : Key := s.filter (fun w => pre.contains w.index)
def rightKey (pre : List Nat) (s : Key) : Key := s.filter (fun w => !pre.contains w.index)

theorem split_key_product (pre : List Nat) (s : Key) (a : Assignment) :
    product s a=product (leftKey pre s) a*product (rightKey pre s) a := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    cases b : pre.contains w.index
    · simp only [leftKey,rightKey,List.filter_cons,b,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,product] at *
      rw [ih]
      ac_rfl
    · simp only [leftKey,rightKey,List.filter_cons,b,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,product] at *
      rw [ih]
      ac_rfl

def Covered (s : Key) (vars : List Nat) : Prop := ∀ w∈s,w.index∈vars

theorem key_agree {s : Key} {a b : Assignment} (h : ∀ w∈s,a w.index=b w.index) :
    product s a=product s b := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    simp only [product,Weight.value,h w (by simp),ih (fun u hu => h u (by simp [hu]))]

theorem left_covered (pre : List Nat) (s : Key) : Covered (leftKey pre s) pre := by
  intro w hw
  exact List.contains_iff_mem.mp (List.mem_filter.mp hw).2

theorem right_covered {pre post : List Nat} {s : Key} (h : Covered s (pre++post)) :
    Covered (rightKey pre s) post := by
  intro w hw
  obtain ⟨hm,no⟩ := List.mem_filter.mp hw
  exact (List.mem_append.mp (h w hm)).resolve_left (by simpa using no)

theorem decode_key {s : Key} {vars : List Nat} (h : Covered s vars) (a : Assignment) :
    product s (InterfaceTable.decode vars (vars.map a))=product s a :=
  key_agree (fun w hw => InterfaceTable.decode_map vars a w.index (h w hw))

def separatedTerm (pre post : List Nat) (t : Term) : CutRank.Term Bits Bits Int :=
  ⟨fun w => t.2*product (leftKey pre t.1) (InterfaceTable.decode pre w),
   fun w => product (rightKey pre t.1) (InterfaceTable.decode post w)⟩

theorem separated_sum (pre post : List Nat) (s : Sum)
    (h : ∀ t∈s,Covered t.1 (pre++post)) (a : Assignment) :
    CutRank.value (s.map (separatedTerm pre post)) (pre.map a) (post.map a)=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,CutRank.value,separatedTerm,value,termValue]
    rw [decode_key (left_covered pre t.1),decode_key (right_covered (h t (by simp))),
      ih (fun e he => h e (by simp [he])),split_key_product pre t.1 a,Int.mul_assoc]

theorem separated_residue {p : Nat} {s : Sum} {f : Formula} {pre post : List Nat}
    (cov : ∀ t∈s,Covered t.1 (pre++post))
    (h : ∀ a,Congruent (p:Int) (value s a)
        (indicator (f.all (fun c => InterfaceTable.clauseTest c a)))) :
    RankCube.ResidueRank.exactSupport p (s.map (separatedTerm pre post)) f pre post := by
  intro a
  rw [separated_sum pre post s cov a]
  exact h a

theorem grid_weighted_rank_lower {p n : Nat} (hp : 1<p) {pre post : List Nat}
    (hn : 0<n) (cut : CutRank.Cut n pre post) (s : Sum)
    (cov : ∀ t∈s,Covered t.1 (pre++post))
    (h : ∀ a,Congruent (p:Int) (value s a)
      (indicator ((CutRank.grid n).all (fun c => InterfaceTable.clauseTest c a)))) :
    2^((n+7)/8)≤s.length := by
  simpa using RankCube.ResidueRank.grid_balanced_residue hp hn cut _ (separated_residue cov h)

theorem no_poly_weighted_residue (coef degree threshold : Nat) :
    ∃ n,threshold≤n ∧ 2≤n ∧ ∀ p : Nat,1<p → ∀ pre post,CutRank.Cut n pre post →
      ∀ s : Sum,(∀ t∈s,Covered t.1 (pre++post)) →
      (∀ a,Congruent (p:Int) (value s a)
        (indicator ((CutRank.grid n).all (fun c => InterfaceTable.clauseTest c a)))) →
      coef*((formulaCode (CutRank.grid n)).length+1)^degree<s.length := by
  obtain ⟨n,large,hn,lt⟩ := CutRank.grid_growth coef degree threshold
  refine ⟨n,large,hn,?_⟩
  intro p hp pre post cut s cov h
  exact Nat.lt_of_lt_of_le lt (grid_weighted_rank_lower hp (by omega) cut s cov h)

end PvsNP.CNF.UnaryWeight
