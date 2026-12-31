import PvsNP.ResidueEarly

/-! A rank-one Boolean cylinder is represented by two sparse sets:
variables required true and variables required false. Contradictory
cylinders evaluate to zero; an empty cylinder evaluates to one. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube
open VariableElimination (override)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)
abbrev Assignment := Nat → Bool

structure Cube where
  pos : List Nat
  neg : List Nat
  deriving DecidableEq, Repr

def unit : Cube := ⟨[],[]⟩
def normalizeSet (s : List Nat) : List Nat := s.eraseDups.mergeSort

theorem normalize_mem {s : List Nat} {x : Nat} : x∈normalizeSet s ↔ x∈s := by
  simp [normalizeSet]

theorem normalize_all (s : List Nat) (f : Nat → Bool) :
    (normalizeSet s).all f=s.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,normalize_mem]

def accepts (c : Cube) (a : Assignment) : Bool :=
  c.pos.all a && c.neg.all (fun i => !a i)

def eval (c : Cube) (a : Assignment) : Int := indicator (accepts c a)
def consistent (c : Cube) : Bool := !(c.pos.any fun i => c.neg.contains i)

theorem inconsistent_eval {c : Cube} (h : consistent c=false) (a : Assignment) :
    eval c a=0 := by
  have e : c.pos.any (fun i => c.neg.contains i)=true := by
    cases b : c.pos.any (fun i => c.neg.contains i)
    · change (!(c.pos.any fun i => c.neg.contains i))=false at h
      rw [b] at h
      contradiction
    · rfl
  obtain ⟨i,hp,hn⟩ := List.any_eq_true.mp e
  have no : accepts c a=false := by
    cases b : accepts c a
    · rfl
    · obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp b
      have v := List.all_eq_true.mp p i hp
      have w := List.all_eq_true.mp n i (List.contains_iff_mem.mp hn)
      simp [v] at w
  simp [eval,no,indicator]

def meet (c d : Cube) : Cube :=
  ⟨normalizeSet (c.pos++d.pos),normalizeSet (c.neg++d.neg)⟩

theorem meet_accepts (c d : Cube) (a : Assignment) :
    accepts (meet c d) a=(accepts c a && accepts d a) := by
  simp only [meet,accepts,normalize_all,List.all_append]
  cases c.pos.all a <;> cases d.pos.all a <;>
    cases c.neg.all (fun i => !a i) <;> cases d.neg.all (fun i => !a i) <;> rfl

theorem meet_eval (c d : Cube) (a : Assignment) :
    eval (meet c d) a=eval c a*eval d a := by
  simp only [eval,meet_accepts,indicator_and]

def uses (x : Nat) (c : Cube) : Bool := c.pos.contains x || c.neg.contains x

theorem absent_eval {x : Nat} {c : Cube} (h : uses x c=false) (a : Assignment) (b : Bool) :
    eval c (override a x b)=eval c a := by
  have hp : x∉c.pos := by
    intro e
    simp [uses] at h
    exact h.1 e
  have hn : x∉c.neg := by
    intro e
    simp [uses] at h
    exact h.2 e
  unfold eval accepts
  congr 1
  have l : c.pos.all (override a x b)=c.pos.all a := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro z i hi
    · simpa [override,show i≠x from fun eq => hp (eq ▸ hi)] using z i hi
    · simpa [override,show i≠x from fun eq => hp (eq ▸ hi)] using z i hi
  have r : c.neg.all (fun i => !(override a x b i))=c.neg.all (fun i => !a i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro z i hi
    · simpa [override,show i≠x from fun eq => hn (eq ▸ hi)] using z i hi
    · simpa [override,show i≠x from fun eq => hn (eq ▸ hi)] using z i hi
  rw [l,r]

def forget (x : Nat) (c : Cube) : Cube :=
  ⟨c.pos.filter (· != x),c.neg.filter (· != x)⟩

def compatible (x : Nat) (b : Bool) (c : Cube) : Bool :=
  if b then !c.neg.contains x else !c.pos.contains x

theorem filter_override (s : List Nat) (x : Nat) (a : Assignment) (b : Bool) :
    s.all (override a x b)=((s.filter (· != x)).all a && (!s.contains x || b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨hm,ne⟩ := List.mem_filter.mp hi
      have d : i≠x := by simpa using ne
      simpa [override,d] using all i hm
    · cases e : s.contains x
      · exact Or.inl rfl
      · exact Or.inr (by simpa [override] using all x (List.contains_iff_mem.mp e))
  · rintro ⟨all,h⟩ i hi
    by_cases e : i=x
    · subst i
      rcases h with no | yes
      · simp at no
        contradiction
      · simp [override,yes]
    · simpa [override,e] using all i (List.mem_filter.mpr ⟨hi,by simp [e]⟩)

theorem neg_override (a : Assignment) (x : Nat) (b : Bool) :
    (fun i => !(override a x b i))=override (fun i => !a i) x (!b) := by
  funext i
  by_cases e : i=x <;> simp [override,e]

theorem restrict_eval (x : Nat) (b : Bool) (c : Cube) (a : Assignment) :
    eval c (override a x b)=if compatible x b c then eval (forget x c) a else 0 := by
  simp only [eval,accepts,neg_override,filter_override,forget,compatible]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,Bool.or_false,Bool.or_true,Bool.and_true] <;>
    cases c.pos.contains x <;> cases c.neg.contains x <;>
    cases (c.pos.filter (· != x)).all a <;>
    cases (c.neg.filter (· != x)).all (fun i => !a i) <;> rfl

def literalCube (l : Literal) : Cube := if l.positive then ⟨[l.index],[]⟩ else ⟨[],[l.index]⟩

theorem literal_eval (l : Literal) (a : Assignment) :
    eval (literalCube l) a=indicator (a l.index==l.positive) := by
  cases b : l.positive <;> cases v : a l.index <;> simp [literalCube,b,eval,accepts,v,indicator]

/-- The false event of a clause is one cylinder. This works for
duplicated literals and tautologies, not just proper clauses. -/
def falseCube (c : Clause) : Cube :=
  ⟨normalizeSet ((c.filter (fun l => !l.positive)).map Literal.index),
   normalizeSet ((c.filter Literal.positive).map Literal.index)⟩

theorem false_cube_accepts (c : Clause) (a : Assignment) :
    accepts (falseCube c) a= !(InterfaceTable.clauseTest c a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,falseCube,normalize_all,Bool.and_eq_true,List.all_eq_true,
    Bool.not_eq_true',InterfaceTable.clauseTest,List.any_eq_false]
  constructor
  · rintro ⟨p,n⟩ l hl eq
    cases b : l.positive
    · have h := p l.index (List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [b]⟩,rfl⟩)
      simp [h,b] at eq
    · have h := n l.index (List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,b⟩,rfl⟩)
      cases v : a l.index <;> simp_all
  · intro h
    constructor
    · intro i hi
      obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hi
      obtain ⟨hl,b⟩ := List.mem_filter.mp hm
      have z := h l hl
      cases v : a l.index <;> simp_all
    · intro i hi
      obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hi
      obtain ⟨hl,b⟩ := List.mem_filter.mp hm
      have z := h l hl
      cases v : a l.index <;> simp_all

theorem clause_eval (c : Clause) (a : Assignment) :
    indicator (InterfaceTable.clauseTest c a)=1-eval (falseCube c) a := by
  rw [eval,false_cube_accepts]
  cases InterfaceTable.clauseTest c a <;> rfl

end PvsNP.CNF.RankCube
