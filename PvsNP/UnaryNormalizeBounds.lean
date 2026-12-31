import PvsNP.UnaryCompressionElimination
import PvsNP.UnaryUnique

/-! Normalization does not introduce variable indices or larger residues.
Consequently the original sorted-key fusion certificate applies. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight.Projective

theorem gcd_scale_index (w : Weight) : (gcdScale w).1.index=w.index := by
  unfold gcdScale
  dsimp only
  split <;> rfl

theorem normalize_weight_index (p : Int) (w : Weight) :
    (normalizeWeight p w).1.index=w.index := by
  unfold normalizeWeight
  split
  next =>
    cases inverse p w.lo <;> simp only [unitScale]
    case none =>
      cases inverse p w.hi
      · exact gcd_scale_index (reduced p w)
      · rfl
  next => exact gcd_scale_index w

theorem normalize_key_map (p : Int) (s : Key) :
    (normalizeKey p s).1=s.map (fun w => (normalizeWeight p w).1) := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    cases h : normalizeWeight p w with
    | mk v c =>
      cases e : normalizeKey p ws with
      | mk tail d =>
        simp only [normalizeKey,h,e,List.map_cons]
        rw [e] at ih
        exact congrArg (v::·) ih

theorem normalize_key_canonical (p : Int) {s : Key} (h : Canonical s) :
    Canonical (normalizeKey p s).1 := by
  rw [normalize_key_map]
  exact h.map _ (by intro w v e; simpa only [normalize_weight_index] using e)

theorem normalize_term_canonical (p : Int) {t : Term} (h : Canonical t.1) :
    Canonical (normalizeTerm p t).1 :=
  clean_canonical (normalize_key_canonical p h)

theorem normalize_term_support (p : Int) (t : Term) :
    (normalizeTerm p t).1.length≤t.1.length := by
  change (clean (normalizeKey p t.1).1).length≤t.1.length
  rw [normalize_key_map]
  unfold clean
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem gcd_scale_range {p : Int} {w : Weight} (h : ReducedWeight p w) :
    ReducedWeight p (gcdScale w).1 := by
  unfold gcdScale
  dsimp only
  split
  · exact h
  · have g : 0≤(↑(w.lo.gcd w.hi) : Int) := by omega
    exact ⟨⟨Int.ediv_nonneg h.1.1 g,Int.lt_of_le_of_lt (Int.ediv_le_self _ h.1.1) h.1.2⟩,
      ⟨Int.ediv_nonneg h.2.1 g,Int.lt_of_le_of_lt (Int.ediv_le_self _ h.2.1) h.2.2⟩⟩

theorem normalize_weight_range {p : Int} (hp : 1<p) (w : Weight) :
    ReducedWeight p (normalizeWeight p w).1 := by
  unfold normalizeWeight
  simp only [hp,ite_true]
  cases inverse p w.lo
  · cases inverse p w.hi
    · exact gcd_scale_range (reduced_weight_range (by omega) w)
    · exact ⟨rem_reduced (by omega) _,rem_reduced (by omega) _⟩
  · exact ⟨rem_reduced (by omega) _,rem_reduced (by omega) _⟩

theorem normalize_key_range {p : Int} (hp : 1<p) (s : Key) :
    ReducedKey p (normalizeKey p s).1 := by
  rw [normalize_key_map]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact normalize_weight_range hp v

theorem normalize_term_range {p : Int} (hp : 1<p) (t : Term) :
    ReducedKey p (normalizeTerm p t).1 ∧ ReducedScalar p (normalizeTerm p t).2 :=
  ⟨clean_reduced (normalize_key_range hp _),rem_reduced (by omega) _⟩

theorem normalized_compact_range {p : Int} (hp : 1<p) (s : Sum) :
    ReducedKeys p (normalizedCompact p s) ∧ ReducedCoeffs p (normalizedCompact p s) := by
  apply And.intro
  · apply compact_reduced_keys
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact (normalize_term_range hp v).1
  · exact compact_reduced_coeffs (by omega) _

theorem compress_loop_range {p : Int} (hp : 1<p) (fuel : Nat) (s : Sum)
    (hs : ReducedKeys p s ∧ ReducedCoeffs p s) :
    ReducedKeys p (compressLoop p fuel s) ∧ ReducedCoeffs p (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ f ih =>
    unfold compressLoop
    split
    · exact hs
    · exact ih _ (normalized_compact_range hp _)

theorem compress_range {p : Int} (hp : 1<p) (s : Sum) :
    ReducedKeys p (compress p s) ∧ ReducedCoeffs p (compress p s) :=
  compress_loop_range hp s.length _ (normalized_compact_range hp s)

theorem normalized_compact_canonical {p : Int} {s : Sum} (h : AllCanonical s) :
    AllCanonical (normalizedCompact p s) := by
  apply compact_canonical
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact normalize_term_canonical p (h v hv)

theorem compress_loop_canonical (p : Int) (fuel : Nat) {s : Sum} (h : AllCanonical s) :
    AllCanonical (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ f ih =>
    unfold compressLoop
    split
    · exact h
    next t e => exact ih (normalized_compact_canonical (merge_once_canonical e h))

theorem compress_canonical {p : Int} {s : Sum} (h : AllCanonical s) :
    AllCanonical (compress p s) := compress_loop_canonical p _ (normalized_compact_canonical h)

theorem compress_loop_unique (p : Int) (fuel : Nat) {s : Sum} (h : Unique s) :
    Unique (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ f ih =>
    unfold compressLoop
    split
    · exact h
    next t e => exact ih (compact_unique p _)

theorem compress_unique (p : Int) (s : Sum) : Unique (compress p s) :=
  compress_loop_unique p _ (compact_unique p _)

theorem compressed_no_diff {p : Int} {s : Sum} (h : AllCanonical s) :
    (compress p s).Pairwise (fun t u => ∀ x,without x t.1≠without x u.1) := by
  have c := compress_canonical (p := p) h
  have no := merge_once_none (compress_fixed p s)
  apply ((compress_unique p s).and no).imp_of_mem
  intro t u ht hu both x eq
  have yes := try_pair_complete (p := p) (c t ht) (c u hu) both.1 eq
  rw [both.2] at yes
  contradiction

/-- Number of recursive Euclidean remainder steps in bezout. -/
def euclidSteps (a b : Nat) : Nat :=
  if _h : a=0 then 0 else 1+euclidSteps (b%a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem two_remainders_half {a r : Nat} (hr : 0<r) (ha : r<a) :
    2*(a%r)<a := by
  by_cases h : 2*r≤a
  · have e := Nat.mod_lt a hr
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : a≥r),Nat.mod_eq_of_lt (by omega : a-r<r)]
    omega

theorem euclid_steps_bits (a b k : Nat) (h : a<2^k) : euclidSteps a b≤2*k := by
  induction k generalizing a b with
  | zero =>
    have e : a=0 := by simp at h; omega
    subst a
    rw [euclidSteps]
    simp
  | succ k ih =>
    rw [euclidSteps]
    split
    · omega
    next ne =>
      rw [euclidSteps]
      split
      · omega
      next nr =>
        have half := two_remainders_half (Nat.pos_of_ne_zero nr)
          (Nat.mod_lt b (Nat.pos_of_ne_zero ne))
        have small : a%(b%a)<2^k := by
          rw [Nat.pow_succ] at h
          omega
        have bound := ih (a%(b%a)) (b%a) small
        omega

theorem euclid_steps_log (a b : Nat) : euclidSteps a b≤2*(a.log2+1) :=
  euclid_steps_bits a b _ Nat.lt_log2_self

end PvsNP.CNF.UnaryWeight.Projective

namespace PvsNP.CNF.UnaryWeight.Compression

def Compressor.PreservesKeys (alg : Compressor) : Prop :=
  ∀ p s, AllCanonical s → AllCanonical (alg.run p s)

theorem projective_preserves : projective.PreservesKeys :=
  fun _ _ h => Projective.compress_canonical h

theorem portfolio_preserves : portfolio.PreservesKeys := by
  intro p s h
  change AllCanonical (Portfolio.prefer (Projective.compress p s) (UnaryWeight.compress p s))
  unfold Portfolio.prefer
  split
  · exact Projective.compress_canonical h
  · exact UnaryWeight.compress_canonical h

theorem baseline_preserves : baseline.PreservesKeys :=
  fun _ _ h => UnaryWeight.compress_canonical h

theorem mul_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    {p : Int} {s t : Sum} (h : AllCanonical t) : AllCanonical (mul alg p s t) := by
  apply algH
  intro v hv
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact clean_canonical (merge_canonical p a.1 (h b hb))

theorem restrict_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    {p : Int} {x : Nat} {b : Bool} {s : Sum} (h : AllCanonical s) :
    AllCanonical (restrict alg p x b s) := by
  apply algH
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact without_canonical (h u hu) x

theorem add_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    {p : Int} {s t : Sum} (h : AllCanonical s) (k : AllCanonical t) :
    AllCanonical (add alg p s t) := by
  apply algH
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact k a ha

theorem condition_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    (p : Int) (x : Nat) (b : Bool) {t : Factor} (h : t.Canonical) :
    AllCanonical (condition alg p x b t) := by
  cases t with
  | clause c => exact algH _ _ (lift_canonical p _)
  | sum s => exact restrict_canonical algH h

theorem branch_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    (p : Int) (x : Nat) (b : Bool) (fs : List Factor)
    (h : ∀ t∈fs,t.Canonical) : AllCanonical (branch alg p x b fs) := by
  induction fs with
  | nil => exact one_canonical p
  | cons t ts ih =>
    simp only [branch]
    split
    · intro a ha; contradiction
    · exact mul_canonical algH (ih (fun q hq => h q (by simp [hq])))

theorem project_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    (p : Int) (x : Nat) (fs : List Factor)
    (h : ∀ t∈fs,t.Canonical) : AllCanonical (project alg p x fs) :=
  add_canonical algH (branch_canonical algH p x false fs h) (branch_canonical algH p x true fs h)

theorem step_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    (p : Int) (x : Nat) {fs : List Factor} (h : ∀ t∈fs,t.Canonical) :
    ∀ t∈step alg p x fs,t.Canonical := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | hm
  · exact project_canonical algH p x _ (fun u hu => h u (List.mem_filter.mp hu).1)
  · exact h t (List.mem_filter.mp hm).1

theorem eliminate_canonical {alg : Compressor} (algH : alg.PreservesKeys)
    (p : Int) (xs : List Nat) {fs : List Factor} (h : ∀ t∈fs,t.Canonical) :
    ∀ t∈eliminate alg p xs fs,t.Canonical := by
  induction xs generalizing fs with
  | nil => exact h
  | cons x xs ih => exact ih (step_canonical algH p x h)

end PvsNP.CNF.UnaryWeight.Compression
