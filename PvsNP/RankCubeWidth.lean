import PvsNP.ResidueGridRank

/-! A cylinder sum factors over every partition. Thus a full
pointwise modular representation of the grid indicator is still
exponentially large for a balanced cut. This does not constrain
a scalar-only contraction which never represents the whole grid. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube
open BooleanPolynomial (Congruent)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

def leftCube (pre : List Nat) (c : Cube) : Cube :=
  ⟨c.pos.filter pre.contains,c.neg.filter pre.contains⟩

def rightCube (pre : List Nat) (c : Cube) : Cube :=
  ⟨c.pos.filter (fun i => !pre.contains i),c.neg.filter (fun i => !pre.contains i)⟩

theorem all_split (xs : List Nat) (p f : Nat → Bool) :
    xs.all f=((xs.filter p).all f && (xs.filter (fun i => !p i)).all f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun i hi => h i (List.mem_filter.mp hi).1,fun i hi => h i (List.mem_filter.mp hi).1⟩
  · rintro ⟨l,r⟩ i hi
    cases b : p i
    · exact r i (List.mem_filter.mpr ⟨hi,by simp [b]⟩)
    · exact l i (List.mem_filter.mpr ⟨hi,b⟩)

theorem cube_split (pre : List Nat) (c : Cube) (a : Assignment) :
    eval c a=eval (leftCube pre c) a*eval (rightCube pre c) a := by
  unfold eval
  rw [←indicator_and]
  congr 1
  unfold accepts leftCube rightCube
  rw [all_split c.pos pre.contains a,all_split c.neg pre.contains (fun i => !a i)]
  cases (c.pos.filter pre.contains).all a <;>
    cases (c.pos.filter (fun i => !pre.contains i)).all a <;>
    cases (c.neg.filter pre.contains).all (fun i => !a i) <;>
    cases (c.neg.filter (fun i => !pre.contains i)).all (fun i => !a i) <;> rfl

def CubeCovered (c : Cube) (s : List Nat) : Prop := ∀ i∈c.pos++c.neg,i∈s

theorem cube_eval_agree {c : Cube} {a b : Assignment}
    (h : ∀ i∈c.pos++c.neg,a i=b i) : eval c a=eval c b := by
  have p : c.pos.all a=c.pos.all b := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro e i hi
    · rw [←h i (List.mem_append_left _ hi)]
      exact e i hi
    · rw [h i (List.mem_append_left _ hi)]
      exact e i hi
  have n : c.neg.all (fun i => !a i)=c.neg.all (fun i => !b i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro e i hi
    · rw [←h i (List.mem_append_right _ hi)]
      exact e i hi
    · rw [h i (List.mem_append_right _ hi)]
      exact e i hi
  simp [eval,accepts,p,n]

theorem left_covered (pre : List Nat) (c : Cube) : CubeCovered (leftCube pre c) pre := by
  intro i hi
  rcases List.mem_append.mp hi with hp | hn
  · exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  · exact List.contains_iff_mem.mp (List.mem_filter.mp hn).2

theorem right_covered {pre post : List Nat} {c : Cube}
    (h : CubeCovered c (pre++post)) : CubeCovered (rightCube pre c) post := by
  intro i hi
  rcases List.mem_append.mp hi with hp | hn
  · obtain ⟨hm,no⟩ := List.mem_filter.mp hp
    have e := List.mem_append.mp (h i (List.mem_append_left _ hm))
    have n : i∉pre := by simpa using no
    exact e.resolve_left n
  · obtain ⟨hm,no⟩ := List.mem_filter.mp hn
    have e := List.mem_append.mp (h i (List.mem_append_right _ hm))
    have n : i∉pre := by simpa using no
    exact e.resolve_left n

theorem decode_eval {c : Cube} {s : List Nat} (h : CubeCovered c s) (a : Assignment) :
    eval c (InterfaceTable.decode s (s.map a))=eval c a :=
  cube_eval_agree (fun i hi => InterfaceTable.decode_map s a i (h i hi))

def separatedTerm (pre post : List Nat) (t : Term) : CutRank.Term Bits Bits Int :=
  ⟨fun w => t.2*eval (leftCube pre t.1) (InterfaceTable.decode pre w),
   fun w => eval (rightCube pre t.1) (InterfaceTable.decode post w)⟩

theorem separated_sum (pre post : List Nat) (s : Sum)
    (h : ∀ t∈s,CubeCovered t.1 (pre++post)) (a : Assignment) :
    CutRank.value (s.map (separatedTerm pre post)) (pre.map a) (post.map a)=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,CutRank.value,separatedTerm,value]
    rw [decode_eval (left_covered pre t.1),decode_eval (right_covered (h t (by simp))),
      ih (fun e he => h e (by simp [he])),cube_split pre t.1 a,Int.mul_assoc]

theorem separated_residue {p : Nat} {s : Sum} {f : Formula} {pre post : List Nat}
    (cov : ∀ t∈s,CubeCovered t.1 (pre++post))
    (h : ∀ a,Congruent (p:Int) (value s a)
        (indicator (f.all (fun c => InterfaceTable.clauseTest c a)))) :
    ResidueRank.exactSupport p (s.map (separatedTerm pre post)) f pre post := by
  intro a
  rw [separated_sum pre post s cov a]
  exact h a

theorem grid_cube_rank_lower {p n : Nat} (hp : 1<p) {pre post : List Nat}
    (hn : 0<n) (cut : CutRank.Cut n pre post) (s : Sum)
    (cov : ∀ t∈s,CubeCovered t.1 (pre++post))
    (h : ∀ a,Congruent (p:Int) (value s a)
      (indicator ((CutRank.grid n).all (fun c => InterfaceTable.clauseTest c a)))) :
    2^((n+7)/8)≤s.length := by
  simpa using ResidueRank.grid_balanced_residue hp hn cut _ (separated_residue cov h)

theorem no_poly_cube_residue (coef degree threshold : Nat) :
    ∃ n,threshold≤n ∧ 2≤n ∧ ∀ p : Nat,1<p → ∀ pre post,CutRank.Cut n pre post →
      ∀ s : Sum,(∀ t∈s,CubeCovered t.1 (pre++post)) →
      (∀ a,Congruent (p:Int) (value s a)
        (indicator ((CutRank.grid n).all (fun c => InterfaceTable.clauseTest c a)))) →
      coef*((formulaCode (CutRank.grid n)).length+1)^degree<s.length := by
  obtain ⟨n,large,hn,lt⟩ := CutRank.grid_growth coef degree threshold
  refine ⟨n,large,hn,?_⟩
  intro p hp pre post cut s cov h
  exact Nat.lt_of_lt_of_le lt (grid_cube_rank_lower hp (by omega) cut s cov h)

end PvsNP.CNF.RankCube
