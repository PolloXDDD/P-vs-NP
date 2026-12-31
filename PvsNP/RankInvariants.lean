import PvsNP.RankAdaptive
import PvsNP.CutRank.Terminals

/-! Actual rank sums carry canonical sparse set keys and reduced
coefficients. Equal keys are merged before each projection returns. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube
open BooleanPolynomial.ModulusCover (smallModulus small_modulus_pos small_modulus_bound)

def CanonicalSet (xs : List Nat) : Prop := xs.Pairwise (· < ·)

theorem canonical_set_normalize (xs : List Nat) : CanonicalSet (normalizeSet xs) := by
  have le := List.pairwise_mergeSort (le := fun a b : Nat => a≤b)
    (fun a b c h k => by simp_all; omega) (fun a b => by simp; omega) xs.eraseDups
  have nd := (List.mergeSort_perm xs.eraseDups (fun a b => a≤b)).nodup_iff.mpr
    (CutRank.nodup_unique xs)
  exact (le.and nd).imp (fun ⟨l,n⟩ => by simp at l; omega)

theorem canonical_nodup {xs : List Nat} (h : CanonicalSet xs) : xs.Nodup :=
  h.imp (fun lt => by omega)

theorem canonical_set_eq {xs ys : List Nat} (h : CanonicalSet xs) (k : CanonicalSet ys)
    (mem : ∀ i,i∈xs ↔ i∈ys) : xs=ys := by
  have perm := (List.perm_ext_iff_of_nodup (canonical_nodup h) (canonical_nodup k)).mpr mem
  exact perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ hab hba => by omega) h k

def Canonical (c : Cube) : Prop := CanonicalSet c.pos ∧ CanonicalSet c.neg

theorem canonical_unit : Canonical unit := by simp [Canonical,CanonicalSet,unit]

theorem canonical_literal (l : Literal) : Canonical (literalCube l) := by
  cases h : l.positive <;> simp [Canonical,CanonicalSet,literalCube,h]

theorem canonical_false (c : Clause) : Canonical (falseCube c) :=
  ⟨canonical_set_normalize _,canonical_set_normalize _⟩

theorem canonical_meet (c d : Cube) : Canonical (meet c d) :=
  ⟨canonical_set_normalize _,canonical_set_normalize _⟩

theorem canonical_forget {c : Cube} (h : Canonical c) (x : Nat) : Canonical (forget x c) :=
  ⟨h.1.filter _,h.2.filter _⟩

theorem insert_key {p : Int} {a t : Term} {s : Sum}
    (h : a∈insert p t s) : a.1=t.1 ∨ ∃ b∈s,a.1=b.1 := by
  induction s with
  | nil =>
    simp [insert] at h
    have e := congrArg (fun z : Term => z.1) h
    exact Or.inl e
  | cons u us ih =>
    unfold insert at h
    split at h
    next eq =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inl ((congrArg Prod.fst e).trans eq)
      · exact Or.inr ⟨a,by simp [hm],rfl⟩
    next ne =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inr ⟨u,by simp,congrArg Prod.fst e⟩
      · rcases ih hm with e | ⟨v,hv,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨v,by simp [hv],e⟩

theorem consolidate_key {p : Int} {a : Term} {s : Sum}
    (h : a∈consolidate p s) : ∃ b∈s,a.1=b.1 := by
  induction s generalizing a with
  | nil => contradiction
  | cons t ts ih =>
    rcases insert_key h with eq | ⟨b,hb,eq⟩
    · exact ⟨t,by simp,eq⟩
    · obtain ⟨v,hv,e⟩ := ih hb
      exact ⟨v,by simp [hv],eq.trans e⟩

theorem compact_key {p : Int} {a : Term} {s : Sum}
    (h : a∈compact p s) : ∃ b∈s,a.1=b.1 :=
  consolidate_key (List.mem_filter.mp h).1

def Unique (s : Sum) : Prop := s.Pairwise (fun a b => a.1≠b.1)

theorem insert_unique {p : Int} {s : Sum} (h : Unique s) (t : Term) :
    Unique (insert p t s) := by
  induction s with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold insert
    split
    next same => exact List.pairwise_cons.mpr ⟨head,tail⟩
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases insert_key hb with eq | ⟨c,hc,eq⟩
      · exact fun ne => diff (ne.trans eq)
      · exact fun ne => head c hc (ne.trans eq)

theorem consolidate_unique (p : Int) (s : Sum) : Unique (consolidate p s) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons t ts ih => exact insert_unique ih t

theorem compact_unique (p : Int) (s : Sum) : Unique (compact p s) :=
  List.Pairwise.filter live (consolidate_unique p s)

def Reduced (p : Int) (s : Sum) : Prop := ∀ t∈s,0≤t.2 ∧ t.2<p

theorem insert_reduced {p : Int} (hp : 0<p) (t : Term) {s : Sum}
    (h : Reduced p s) : Reduced p (insert p t s) := by
  induction s with
  | nil =>
    intro a ha
    simp [insert] at ha
    subst a
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩
  | cons a as ih =>
    have ht : Reduced p as := fun v hv => h v (by simp [hv])
    intro v hv
    unfold insert at hv
    split at hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩
      · exact ht v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact h v (by simp)
      · exact ih ht v hv

theorem consolidate_reduced {p : Int} (hp : 0<p) (s : Sum) :
    Reduced p (consolidate p s) := by
  induction s with
  | nil => intro t ht; contradiction
  | cons t ts ih => exact insert_reduced hp t ih

theorem compact_reduced {p : Int} (hp : 0<p) (s : Sum) :
    Reduced p (compact p s) :=
  fun t ht => consolidate_reduced hp s t (List.mem_filter.mp ht).1

theorem project_reduced {p : Int} (hp : 0<p) (x : Nat) (fs : List Factor) :
    Reduced p (project p x fs) := compact_reduced hp _

theorem project_unique (p : Int) (x : Nat) (fs : List Factor) :
    Unique (project p x fs) := compact_unique p _

theorem small_project_term {n i : Nat} (hi : i≤n) (x : Nat) (fs : List Factor)
    {t : Term} (ht : t∈project (smallModulus n i) x fs) :
    0≤t.2 ∧ t.2<4*(↑n : Int)+3 := by
  have e := project_reduced (small_modulus_pos n i) x fs t ht
  exact ⟨e.1,Int.lt_of_lt_of_le e.2 (small_modulus_bound hi)⟩

def AllCanonical (s : Sum) : Prop := ∀ t∈s,Canonical t.1

theorem compact_canonical {p : Int} {s : Sum} (h : AllCanonical s) :
    AllCanonical (compact p s) := by
  intro t ht
  obtain ⟨u,hu,eq⟩ := compact_key ht
  rw [eq]
  exact h u hu

theorem add_canonical {p : Int} {s t : Sum} (h : AllCanonical s) (k : AllCanonical t) :
    AllCanonical (add p s t) := by
  apply compact_canonical
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact k a ha

theorem mul_canonical (p : Int) (s t : Sum) : AllCanonical (mul p s t) := by
  apply compact_canonical
  intro a ha
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  exact canonical_meet u.1 v.1

theorem one_canonical (p : Int) : AllCanonical (one p) := by
  apply compact_canonical
  intro t ht
  simp at ht
  subst t
  exact canonical_unit

theorem encode_canonical (p : Int) (c : Clause) : AllCanonical (encodeClause p c) := by
  cases c with
  | nil => intro t ht; contradiction
  | cons l cs =>
    cases cs with
    | nil =>
      apply compact_canonical
      intro t ht
      simp at ht
      subst t
      exact canonical_literal l
    | cons u us =>
      apply compact_canonical
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact canonical_unit
      · exact canonical_false _

theorem restrict_raw_canonical {x : Nat} {b : Bool} {s : Sum}
    (h : AllCanonical s) : AllCanonical (restrictRaw x b s) := by
  induction s with
  | nil => intro t ht; contradiction
  | cons t ts ih =>
    have tail := ih (fun u hu => h u (by simp [hu]))
    intro a ha
    unfold restrictRaw at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | hm
      · exact canonical_forget (h t (by simp)) x
      · exact tail a hm
    · exact tail a ha

theorem restrict_canonical {p : Int} {x : Nat} {b : Bool} {s : Sum} (h : AllCanonical s) :
    AllCanonical (restrict p x b s) :=
  compact_canonical (restrict_raw_canonical h)

def Factor.Canonical : Factor → Prop
  | .clause _ => True
  | .sum s => AllCanonical s

theorem condition_canonical (p : Int) (x : Nat) (b : Bool) {t : Factor} (h : t.Canonical) :
    AllCanonical (condition p x b t) := by
  cases t with
  | clause c =>
    simp only [condition,conditionClause]
    split
    · exact one_canonical p
    · exact encode_canonical p _
  | sum s => exact restrict_canonical h

theorem branch_canonical (p : Int) (x : Nat) (b : Bool) (fs : List Factor) :
    (∀ t∈fs,t.Canonical) → AllCanonical (branch p x b fs) := by
  intro h
  cases fs with
  | nil => exact one_canonical p
  | cons t ts =>
    simp only [branch]
    split
    · intro a ha; contradiction
    · exact mul_canonical p _ _

theorem project_canonical (p : Int) (x : Nat) (fs : List Factor)
    (h : ∀ t∈fs,t.Canonical) : AllCanonical (project p x fs) :=
  add_canonical (branch_canonical p x false fs h) (branch_canonical p x true fs h)

theorem step_canonical (p : Int) (x : Nat) {fs : List Factor} (h : ∀ t∈fs,t.Canonical) :
    ∀ t∈step p x fs,t.Canonical := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | hm
  · exact project_canonical p x _ (fun u hu => h u (List.mem_filter.mp hu).1)
  · exact h t (List.mem_filter.mp hm).1

theorem eliminate_canonical (p : Int) (xs : List Nat) {fs : List Factor}
    (h : ∀ t∈fs,t.Canonical) : ∀ t∈eliminate p xs fs,t.Canonical := by
  induction xs generalizing fs with
  | nil => exact h
  | cons x xs ih => exact ih (step_canonical p x h)

theorem compile_canonical (f : Formula) : ∀ t∈compile f,t.Canonical := by
  intro t ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  trivial

end PvsNP.CNF.RankCube
