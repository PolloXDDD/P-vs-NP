import PvsNP.AssignmentGluing

/-! Exact existential elimination of one Boolean variable by resolution.
Tautological clauses containing both signs of that variable disappear;
all other affected clauses are paired across opposite signs. -/
set_option autoImplicit false
namespace PvsNP.CNF.VariableElimination
open Residual (satisfies)

def holds (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, a l.index=l.positive

def has (x : Nat) (b : Bool) (c : Clause) : Bool :=
  c.any fun l => l.index==x && l.positive==b

def strip (x : Nat) (c : Clause) : Clause :=
  c.filter fun l => l.index != x

def positive (x : Nat) (f : Formula) : Formula :=
  f.filter fun c => has x true c && !has x false c

def negative (x : Nat) (f : Formula) : Formula :=
  f.filter fun c => has x false c && !has x true c

def untouched (x : Nat) (f : Formula) : Formula :=
  f.filter fun c => !has x true c && !has x false c

def resolve (x : Nat) (p n : Clause) : Clause := strip x p ++ strip x n

def eliminate (x : Nat) (f : Formula) : Formula :=
  untouched x f ++ (positive x f).flatMap fun p =>
    (negative x f).map (resolve x p)

def override (a : Nat → Bool) (x : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i=x then b else a i

theorem has_exact (x : Nat) (b : Bool) (c : Clause) :
    has x b c=true ↔ ∃ l ∈ c, l.index=x ∧ l.positive=b := by
  simp [has,List.any_eq_true]

theorem has_false (x : Nat) (b : Bool) (c : Clause) :
    has x b c=false ↔ ¬ ∃ l ∈ c, l.index=x ∧ l.positive=b := by
  rw [←has_exact]
  cases has x b c <;> simp

theorem holds_override (a : Nat → Bool) (x : Nat) (b : Bool) (c : Clause) :
    holds (override a x b) c ↔ holds a (strip x c) ∨ has x b c=true := by
  constructor
  · rintro ⟨l,hl,eq⟩
    by_cases e : l.index=x
    · exact .inr ((has_exact x b c).mpr ⟨l,hl,e,by simpa [override,e] using eq.symm⟩)
    · exact .inl ⟨l,List.mem_filter.mpr ⟨hl,by simp [e]⟩,by simpa [override,e] using eq⟩
  · rintro (⟨l,hl,eq⟩ | h)
    · obtain ⟨hc,keep⟩ := List.mem_filter.mp hl
      have ne : l.index≠x := by simpa using keep
      exact ⟨l,hc,by simp [override,ne,eq]⟩
    · obtain ⟨l,hl,eq,bv⟩ := (has_exact x b c).mp h
      exact ⟨l,hl,by simp [override,eq,bv]⟩

theorem holds_append (a : Nat → Bool) (p n : Clause) :
    holds a (p++n) ↔ holds a p ∨ holds a n := by
  simp only [holds,List.mem_append]
  constructor
  · rintro ⟨l,h,eq⟩
    exact h.elim (fun hp => .inl ⟨l,hp,eq⟩) (fun hn => .inr ⟨l,hn,eq⟩)
  · rintro (⟨l,h,eq⟩ | ⟨l,h,eq⟩)
    · exact ⟨l,.inl h,eq⟩
    · exact ⟨l,.inr h,eq⟩

theorem absent_index {x : Nat} {c : Clause}
    (hp : has x true c=false) (hn : has x false c=false) :
    ∀ l ∈ c, l.index≠x := by
  intro l hl eq
  cases b : l.positive
  · exact (has_false x false c).mp hn ⟨l,hl,eq,b⟩
  · exact (has_false x true c).mp hp ⟨l,hl,eq,b⟩

theorem strip_absent {x : Nat} {c : Clause}
    (hp : has x true c=false) (hn : has x false c=false) : strip x c=c := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp [absent_index hp hn l hl]

theorem mem_positive (x : Nat) (f : Formula) (c : Clause) :
    c∈positive x f ↔ c∈f ∧ has x true c=true ∧ has x false c=false := by
  simp [positive]
theorem mem_negative (x : Nat) (f : Formula) (c : Clause) :
    c∈negative x f ↔ c∈f ∧ has x false c=true ∧ has x true c=false := by
  simp [negative]
theorem mem_untouched (x : Nat) (f : Formula) (c : Clause) :
    c∈untouched x f ↔ c∈f ∧ has x true c=false ∧ has x false c=false := by
  simp [untouched]

theorem resolve_mem {x : Nat} {f : Formula} {p n : Clause}
    (hp : p∈positive x f) (hn : n∈negative x f) : resolve x p n∈eliminate x f :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨n,hn,rfl⟩⟩))

/-- This is existential projection, not just equisatisfiability: it
preserves the allowed assignments of all other variables exactly. -/
theorem eliminate_correct (x : Nat) (f : Formula) (a : Nat → Bool) :
    satisfies a (eliminate x f) ↔ ∃ b, satisfies (override a x b) f := by
  constructor
  · intro h
    have orig (c : Clause) (hc : c∈untouched x f) : holds a c :=
      h c (List.mem_append.mpr (.inl hc))
    have pair (p n : Clause) (hp : p∈positive x f) (hn : n∈negative x f) :
        holds a (strip x p) ∨ holds a (strip x n) :=
      (holds_append _ _ _).mp (h _ (resolve_mem hp hn))
    classical
    by_cases all : ∀ p ∈ positive x f, holds a (strip x p)
    · refine ⟨false,?_⟩
      intro c hc
      apply (holds_override a x false c).mpr
      cases hp : has x true c <;> cases hn : has x false c
      · exact .inl (by rw [strip_absent hp hn]; exact orig c ((mem_untouched x f c).mpr ⟨hc,hp,hn⟩))
      · exact .inr rfl
      · exact .inl (all c ((mem_positive x f c).mpr ⟨hc,hp,hn⟩))
      · exact .inr rfl
    · have bad : ∃ p∈positive x f, ¬ holds a (strip x p) := by
        apply Classical.byContradiction
        intro no
        exact all (fun p hp => Classical.byContradiction fun ne => no ⟨p,hp,ne⟩)
      obtain ⟨p,hp,fail⟩ := bad
      refine ⟨true,?_⟩
      intro c hc
      apply (holds_override a x true c).mpr
      cases hpc : has x true c <;> cases hnc : has x false c
      · exact .inl (by rw [strip_absent hpc hnc]; exact orig c ((mem_untouched x f c).mpr ⟨hc,hpc,hnc⟩))
      · exact .inl ((pair p c hp ((mem_negative x f c).mpr ⟨hc,hnc,hpc⟩)).resolve_left fail)
      · exact .inr rfl
      · exact .inr rfl
  · rintro ⟨b,h⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨mem,hp,hn⟩ := (mem_untouched x f c).mp hc
      have r := (holds_override a x b c).mp (h c mem)
      rw [strip_absent hp hn] at r
      rcases r with good | bad
      · exact good
      · cases b <;> simp_all
    · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      obtain ⟨pf,pt,pfalse⟩ := (mem_positive x f p).mp hp
      obtain ⟨nf,nt,nfalse⟩ := (mem_negative x f n).mp hn
      apply (holds_append a _ _).mpr
      cases b
      · exact .inl (((holds_override a x false p).mp (h p pf)).resolve_right (by simp [pfalse]))
      · exact .inr (((holds_override a x true n).mp (h n nf)).resolve_right (by simp [nfalse]))

theorem eliminated_absent (x : Nat) (f : Formula) (c : Clause) (hc : c∈eliminate x f)
    (l : Literal) (hl : l∈c) : l.index≠x := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨_,hp,hn⟩ := (mem_untouched x f c).mp hc
    exact absent_index hp hn l hl
  · obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hl with h | h <;>
      exact (by simpa using (List.mem_filter.mp h).2)

theorem eliminate_sat (x : Nat) (f : Formula) : Satisfiable (eliminate x f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,hb⟩ := (eliminate_correct x f a).mp h
    exact ⟨override a x b,hb⟩
  · rintro ⟨a,h⟩
    refine ⟨a,(eliminate_correct x f a).mpr ⟨a x,?_⟩⟩
    have eq : override a x (a x)=a := by
      funext i
      by_cases hi : i=x <;> simp [override,hi]
    rw [eq]
    exact h

theorem eliminate_clause_count (x : Nat) (f : Formula) :
    (eliminate x f).length=(untouched x f).length+(positive x f).length*(negative x f).length := by
  simp only [eliminate,List.length_append]
  induction positive x f with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    omega


theorem eliminate_literal_origin (x : Nat) (f : Formula) (c : Clause)
    (hc : c∈eliminate x f) (l : Literal) (hl : l∈c) :
    ∃ d∈f, l∈d := by
  rcases List.mem_append.mp hc with hc | hc
  · exact ⟨c,((mem_untouched x f c).mp hc).1,hl⟩
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hl with h | h
    · exact ⟨p,((mem_positive x f p).mp hp).1,(List.mem_filter.mp h).1⟩
    · exact ⟨n,((mem_negative x f n).mp hn).1,(List.mem_filter.mp h).1⟩

def eliminateMany : List Nat → Formula → Formula
  | [],f => f
  | x::xs,f => eliminate x (eliminateMany xs f)

def AgreeOutside (xs : List Nat) (a b : Nat → Bool) : Prop :=
  ∀ i, i∉xs → a i=b i

/-- Exact simultaneous existential projection, with no assumptions
    about variable order or repeated indices. -/
theorem eliminateMany_correct (xs : List Nat) (f : Formula) (a : Nat → Bool) :
    satisfies a (eliminateMany xs f) ↔ ∃ b, AgreeOutside xs a b ∧ satisfies b f := by
  induction xs generalizing a with
  | nil =>
    constructor
    · intro h
      exact ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨b,eq,h⟩
      have ab : a=b := by funext i; exact eq i (by simp)
      simpa [eliminateMany,ab] using h
  | cons x xs ih =>
    rw [eliminateMany,eliminate_correct]
    constructor
    · rintro ⟨bit,h⟩
      obtain ⟨b,agree,model⟩ := (ih (override a x bit)).mp h
      refine ⟨b,?_,model⟩
      intro i hi
      have ne : i≠x := fun e => hi (by simp [e])
      have notin : i∉xs := fun mem => hi (by simp [mem])
      simpa [override,ne] using agree i notin
    · rintro ⟨b,agree,model⟩
      refine ⟨b x,(ih (override a x (b x))).mpr ⟨b,?_,model⟩⟩
      intro i hi
      by_cases e : i=x
      · simp [override,e]
      · have notin : i∉x::xs := by simp [e,hi]
        simp [override,e,agree i notin]

theorem eliminateMany_absent (xs : List Nat) (f : Formula) (c : Clause)
    (hc : c∈eliminateMany xs f) (l : Literal) (hl : l∈c) :
    l.index∉xs := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    intro mem
    rcases List.mem_cons.mp mem with e | h
    · exact eliminated_absent x _ c hc l hl e
    · obtain ⟨d,hd,hm⟩ := eliminate_literal_origin x _ c hc l hl
      exact ih d hd hm h

end PvsNP.CNF.VariableElimination
