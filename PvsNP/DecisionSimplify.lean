import PvsNP.AffineExtract

/-! Satisfiability-preserving simplification before scalar counting.
Assignments are retained as a trail, so a residual witness can be
extended to a witness of the original formula. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionSimplify
open Residual (satisfies)
open VariableElimination (has strip override holds has_exact holds_override)

def assign (l : Literal) : Formula → Formula
  | [] => []
  | c::cs => if has l.index l.positive c then assign l cs
             else strip l.index c::assign l cs

theorem assign_exact (l : Literal) (f : Formula) (a : Nat → Bool) :
    satisfies a (assign l f) ↔ satisfies (override a l.index l.positive) f := by
  induction f with
  | nil => simp [assign,satisfies]
  | cons c cs ih =>
    unfold assign
    split
    next yes =>
      constructor
      · intro h d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact (holds_override a l.index l.positive d).mpr (.inr yes)
        · exact ih.mp h d hd
      · intro h
        exact ih.mpr (fun d hd => h d (by simp [hd]))
    next no =>
      constructor
      · intro h d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact (holds_override a l.index l.positive d).mpr (.inl (h (strip l.index d) (by simp)))
        · exact (ih.mp (fun t ht => h t (by simp [ht]))) d hd
      · intro h d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ((holds_override a l.index l.positive c).mp (h c (by simp))).resolve_right no
        · exact ih.mpr (fun t ht => h t (by simp [ht])) d hd

def unit (f : Formula) : Option Literal :=
  f.findSome? fun c => match c with
    | [l] => some l
    | _ => none

def pureLit (f : Formula) (l : Literal) : Bool :=
  !(f.any fun c => has l.index (!l.positive) c)

def choose (f : Formula) : Option Literal :=
  match unit f with
  | some l => some l
  | none => f.flatten.find? (pureLit f)

theorem unit_mem {f : Formula} {l : Literal} (h : unit f=some l) : [l]∈f := by
  induction f with
  | nil => contradiction
  | cons c cs ih =>
    cases c with
    | nil => exact List.mem_cons_of_mem _ (ih h)
    | cons k tail =>
      cases tail with
      | nil =>
        have e : k=l := Option.some.inj h
        simp [e]
      | cons q qs => exact List.mem_cons_of_mem _ (ih h)

theorem unit_safe {f : Formula} {l : Literal} (h : [l]∈f)
    {a : Nat → Bool} (m : satisfies a f) :
    satisfies (override a l.index l.positive) f := by
  obtain ⟨k,hk,e⟩ := m [l] h
  have eq : k=l := by simpa using hk
  subst k
  have same : override a l.index l.positive=a := by
    funext x
    by_cases q : x=l.index
    · subst x; simp [override,e]
    · simp [override,q]
  rwa [same]

theorem pure_safe {f : Formula} {l : Literal} (h : pureLit f l=true)
    {a : Nat → Bool} (m : satisfies a f) :
    satisfies (override a l.index l.positive) f := by
  intro c hc
  obtain ⟨k,hk,eq⟩ := m c hc
  by_cases e : k.index=l.index
  · have same : k.positive=l.positive := by
      apply Classical.byContradiction
      intro ne
      have neg : k.positive= !l.positive := by cases hkbit : k.positive <;> cases hlbit : l.positive <;> simp_all
      have hasNeg := (has_exact l.index (!l.positive) c).mpr ⟨k,hk,e,neg⟩
      have yes := List.any_eq_true.mpr ⟨c,hc,hasNeg⟩
      simp [pureLit,yes] at h
    exact ⟨k,hk,by simp [override,e,same]⟩
  · exact ⟨k,hk,by simp [override,e,eq]⟩

theorem choose_safe {f : Formula} {l : Literal} (h : choose f=some l)
    {a : Nat → Bool} (m : satisfies a f) :
    satisfies (override a l.index l.positive) f := by
  unfold choose at h
  cases e : unit f with
  | none => rw [e] at h; exact pure_safe (List.find?_some h) m
  | some k =>
    rw [e] at h
    have eq := Option.some.inj h
    subst k
    exact unit_safe (unit_mem e) m

theorem choose_mem {f : Formula} {l : Literal} (h : choose f=some l) :
    ∃ c∈f,l∈c := by
  unfold choose at h
  cases e : unit f with
  | none =>
    rw [e] at h
    exact List.mem_flatten.mp (List.mem_of_find?_eq_some h)
  | some k =>
    rw [e] at h
    have eq := Option.some.inj h
    subst k
    exact ⟨[l],unit_mem e,by simp⟩

theorem assign_sat {f : Formula} {l : Literal} (h : choose f=some l) :
    Satisfiable (assign l f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨a,m⟩
    exact ⟨_,(assign_exact l f a).mp m⟩
  · rintro ⟨a,m⟩
    exact ⟨a,(assign_exact l f a).mpr (choose_safe h m)⟩

theorem literal_count_cons (c : Clause) (f : Formula) :
    literalCount (c::f)=c.length+literalCount f := by simp [literalCount]

theorem assign_count_le (l : Literal) (f : Formula) : literalCount (assign l f)≤literalCount f := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [assign,literal_count_cons]
    split
    · omega
    · rw [literal_count_cons]
      have h := List.length_filter_le (fun k : Literal => k.index != l.index) c
      change (strip l.index c).length≤c.length at h
      omega

theorem assign_count_lt {l : Literal} {f : Formula} (h : ∃ c∈f,l∈c) :
    literalCount (assign l f)<literalCount f := by
  induction f with
  | nil => simp at h
  | cons c cs ih =>
    have le := assign_count_le l cs
    simp only [assign,literal_count_cons]
    obtain ⟨d,hd,hl⟩ := h
    rcases List.mem_cons.mp hd with rfl | hd
    · have yes := (has_exact l.index l.positive d).mpr ⟨l,hl,rfl,rfl⟩
      simp only [yes,ite_true]
      have len : 0<d.length := List.length_pos_of_mem hl
      omega
    · have lt := ih ⟨d,hd,hl⟩
      split
      · omega
      · rw [literal_count_cons]
        have h := List.length_filter_le (fun k : Literal => k.index != l.index) c
        change (strip l.index c).length≤c.length at h
        omega

abbrev Trail := List Literal
abbrev Result := Formula × Trail

def restore : Trail → (Nat → Bool) → Nat → Bool
  | [],a => a
  | l::ls,a => override (restore ls a) l.index l.positive

def simplify : Nat → Formula → Result
  | 0,f => (f,[])
  | fuel+1,f =>
    match choose f with
    | none => (f,[])
    | some l =>
      let (r,ls) := simplify fuel (assign l f)
      (r,l::ls)

theorem simplify_exact (fuel : Nat) (f : Formula) (a : Nat → Bool) :
    satisfies a (simplify fuel f).1 ↔ satisfies (restore (simplify fuel f).2 a) f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    simp only [simplify]
    cases e : choose f with
    | none => rfl
    | some l =>
      cases r : simplify fuel (assign l f) with
      | mk g trail =>
        have h := ih (assign l f)
        change satisfies a (simplify fuel (assign l f)).1 ↔ satisfies (override (restore (simplify fuel (assign l f)).2 a) l.index l.positive) f
        rw [r] at h ⊢
        exact h.trans (assign_exact l f (restore trail a))

theorem simplify_sat (fuel : Nat) (f : Formula) :
    Satisfiable (simplify fuel f).1 ↔ Satisfiable f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    simp only [simplify]
    cases e : choose f with
    | none => rfl
    | some l =>
      cases r : simplify fuel (assign l f) with
      | mk g trail =>
        have h := ih (assign l f)
        change Satisfiable (simplify fuel (assign l f)).1 ↔ Satisfiable f
        rw [r] at h ⊢
        exact h.trans (assign_sat e)

theorem simplify_fixed (fuel : Nat) (f : Formula) (h : literalCount f≤fuel) :
    choose (simplify fuel f).1=none := by
  induction fuel generalizing f with
  | zero =>
    cases e : choose f with
    | none => exact e
    | some l =>
      have lt := assign_count_lt (choose_mem e)
      omega
  | succ fuel ih =>
    simp only [simplify]
    cases e : choose f with
    | none => exact e
    | some l =>
      cases r : simplify fuel (assign l f) with
      | mk g trail =>
        have lt := assign_count_lt (choose_mem e)
        have eq := ih (assign l f) (by omega)
        change choose (simplify fuel (assign l f)).1=none
        rw [r] at eq ⊢
        exact eq

def taut (c : Clause) : Bool := c.any fun l => has l.index (!l.positive) c

theorem taut_holds {c : Clause} (h : taut c=true) (a : Nat → Bool) : holds a c := by
  obtain ⟨l,hl,hneg⟩ := List.any_eq_true.mp h
  obtain ⟨k,hk,idx,sign⟩ := (has_exact l.index (!l.positive) c).mp hneg
  by_cases e : a l.index=l.positive
  · exact ⟨l,hl,e⟩
  · refine ⟨k,hk,?_⟩
    rw [idx,sign]
    cases ha : a l.index <;> cases hp : l.positive <;> simp_all

def clean (f : Formula) : Formula := (f.filter fun c => !taut c).map List.eraseDups

theorem clean_exact (f : Formula) (a : Nat → Bool) :
    satisfies a (clean f) ↔ satisfies a f := by
  constructor
  · intro h c hc
    cases e : taut c
    · have mem : c.eraseDups∈clean f := List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,by simp [e]⟩,rfl⟩
      obtain ⟨l,hl,eq⟩ := h _ mem
      exact ⟨l,List.mem_eraseDups.mp hl,eq⟩
    · exact taut_holds e a
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,eq⟩ := h d (List.mem_filter.mp hd).1
    exact ⟨l,List.mem_eraseDups.mpr hl,eq⟩

def preprocess (f : Formula) : Result :=
  let g := clean f
  simplify (literalCount g) g

theorem preprocess_exact (f : Formula) (a : Nat → Bool) :
    satisfies a (preprocess f).1 ↔ satisfies (restore (preprocess f).2 a) f :=
  (simplify_exact _ _ _).trans (clean_exact _ _)

theorem preprocess_sat (f : Formula) :
    Satisfiable (preprocess f).1 ↔ Satisfiable f :=
  (simplify_sat _ _).trans (exists_congr (clean_exact f))

theorem preprocess_fixed (f : Formula) : choose (preprocess f).1=none :=
  simplify_fixed _ _ (Nat.le_refl _)

end PvsNP.CNF.DecisionSimplify
