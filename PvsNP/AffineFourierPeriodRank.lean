import PvsNP.AffineFourierPeriodCap
import PvsNP.AffineFourierIndependentProfile

/-! The full translation-invariance space is maximal. Any linear
space of valid periods has dimension at most this space; its
codimension therefore gives the smallest linear quotient dimension. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def semanticRank (n : Nat) (f : FormCNF) : Nat :=
  match buildPlan n (semanticRows n f) with
  | none => n
  | some p => pivotCount p

theorem semantic_space_exists {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    ∃ s : Space, normalizeSpace n (semanticRows n f)=some s ∧ s.Valid n ∧
      ∀ k : Bits,k.length=n → (Model s.basis k ↔ SemanticPeriod n f k) := by
  obtain ⟨p,ep⟩ := semantic_plan_exists hf
  let s : Space := ⟨signature p,p.basis⟩
  have e : normalizeSpace n (semanticRows n f)=some s := by simp [normalizeSpace,ep,s]
  obtain ⟨hv,eq,_⟩ := normalize_space_valid (semantic_rows_bounded hf) e
  exact ⟨s,e,hv,fun k hk => (eq k hk).trans (semantic_period_iff hf hk).symm⟩

theorem semantic_rank_identity {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    semanticRank n f+nullity n (normalizeSpace n (semanticRows n f))=n := by
  obtain ⟨p,ep⟩ := semantic_plan_exists hf
  have w := (plan_sound (semantic_rows_bounded hf) ep).1
  simp only [semanticRank,ep,normalizeSpace,Option.map_some,nullity,signature]
  exact (pivot_free_width p).trans w

theorem semantic_rank_minimal {n : Nat} {f : FormCNF} {s : Space}
    (hf : FormBounded n f) (hs : s.Valid n)
    (h : ∀ k : Bits,k.length=n → Model s.basis k → SemanticPeriod n f k) :
    semanticRank n f+s.key.free≤n := by
  obtain ⟨t,et,ht,eq⟩ := semantic_space_exists hf
  have le := dimension_le hs ht (fun k hk m => (eq k hk).mpr (h k hk m))
  have dim := semantic_rank_identity hf
  rw [et] at dim
  change semanticRank n f+t.key.free=n at dim
  omega

theorem semantic_rank_le_observable {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    semanticRank n f≤observableRank n f := by
  obtain ⟨p,ep,hp,eq⟩ := suffix_exists hf
  have h := semantic_rank_minimal hf hp (fun k hk m =>
    literal_kernel_is_period hk ((eq k hk).mp m))
  have d := observable_rank_identity hf
  rw [ep] at d
  change observableRank n f+p.key.free=n at d
  omega

/-- Semantic codimension is an invariant of the Boolean function,
independent of clause order, duplicates, or redundant literals. -/
theorem semantic_rank_congr {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g)
    (e : ∀ a : Bits,a.length=n → testForms f a=testForms g a) :
    semanticRank n f=semanticRank n g := by
  have equiv : ∀ k : Bits,k.length=n → (SemanticPeriod n f k ↔ SemanticPeriod n g k) := by
    intro k hk
    constructor <;> intro h <;> refine ⟨hk,fun a ha => ?_⟩
    · rw [←e _ (by rw [add_bits_length,ha,hk,Nat.max_self]),←e _ ha,h.2 a ha]
    · rw [e _ (by rw [add_bits_length,ha,hk,Nat.max_self]),e _ ha,h.2 a ha]
  obtain ⟨p,ep,hp,eqp⟩ := semantic_space_exists hf
  obtain ⟨q,eq,hq,eqq⟩ := semantic_space_exists hg
  have a := dimension_le hp hq (fun k hk m => (eqq k hk).mpr ((equiv k hk).mp ((eqp k hk).mp m)))
  have b := dimension_le hq hp (fun k hk m => (eqp k hk).mpr ((equiv k hk).mpr ((eqq k hk).mp m)))
  have x := semantic_rank_identity hf
  have y := semantic_rank_identity hg
  rw [ep] at x
  rw [eq] at y
  change semanticRank n f+p.key.free=n at x
  change semanticRank n g+q.key.free=n at y
  omega

theorem semantic_rank_zero_iff {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    semanticRank n f=0 ↔ ∀ a b : Bits,a.length=n → b.length=n → testForms f a=testForms f b := by
  constructor
  · intro h a b ha hb
    obtain ⟨p,ep⟩ := semantic_plan_exists hf
    have width := (plan_sound (semantic_rows_bounded hf) ep).1
    have r : pivotCount p=0 := by simpa [semanticRank,ep] using h
    have za : quotientSeed p a=[] := List.length_eq_zero_iff.mp ((pivot_seed_length p _).trans r)
    have zb : quotientSeed p b=[] := List.length_eq_zero_iff.mp ((pivot_seed_length p _).trans r)
    have ea := semantic_decoded hf ep (quotientSeed p a) (freeSeed p a)
    have eb := semantic_decoded hf ep (quotientSeed p b) (freeSeed p b)
    rw [decode_pair_inverse p (ha.trans width.symm),za] at ea
    rw [decode_pair_inverse p (hb.trans width.symm),zb] at eb
    exact ea.trans eb.symm
  · intro h
    let s := Frontier.fullSpace n
    have e : normalizeSpace n []=some s := by simp [s,Frontier.normalize_empty]
    obtain ⟨hs,_,dim⟩ := normalize_space_valid (n:=n) (rs:=[]) (by intro r hr; contradiction) e
    have free : s.key.free=n := by simp [s,Frontier.fullSpace,signature,Frontier.free_plan_count]
    have le := semantic_rank_minimal hf hs (fun k hk _ => ⟨hk,fun a ha => h _ _ (by rw [add_bits_length,ha,hk,Nat.max_self]) ha⟩)
    omega

/-- A formula with an odd number of satisfying assignments has
no nontrivial translation quotient. In particular unique-SAT
instances cannot be compressed this way. -/
theorem odd_count_full_semantic_rank {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (odd : countForms n [] f % 2=1) : semanticRank n f=n := by
  obtain ⟨p,ep⟩ := semantic_plan_exists hf
  have count := semantic_quotient_count hf ep
  have width := (plan_sound (semantic_rows_bounded hf) ep).1
  have free : p.freeCount=0 := by
    cases h : p.freeCount with
    | zero => rfl
    | succ d =>
      have even : 2 ∣ countForms n [] f := by
        refine ⟨2^d*countForms (pivotCount p) [] (quotientFormula p f),?_⟩
        rw [count,h,Nat.pow_succ]
        ac_rfl
      have z := Nat.mod_eq_zero_of_dvd even
      omega
  have dim := (pivot_free_width p).trans width
  simp only [semanticRank,ep]
  omega

end PvsNP.CNF.Affine.Fourier
