import PvsNP.UnaryHubFamily

/-! All executable scalar factors are reduced modulo the query
modulus. The integer products in semantic equalities are not
materialized by the residue evaluator. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial.ModulusCover (smallModulus small_modulus_pos small_modulus_bound)

def ReducedScalar (p v : Int) : Prop := 0≤v ∧ v<p
def ReducedWeight (p : Int) (w : Weight) : Prop := ReducedScalar p w.lo ∧ ReducedScalar p w.hi
def ReducedKey (p : Int) (s : Key) : Prop := ∀ w∈s,ReducedWeight p w
def ReducedKeys (p : Int) (s : Sum) : Prop := ∀ t∈s,ReducedKey p t.1
def ReducedCoeffs (p : Int) (s : Sum) : Prop := ∀ t∈s,ReducedScalar p t.2

theorem rem_reduced {p : Int} (hp : 0<p) (v : Int) : ReducedScalar p (v%p) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩

theorem reduced_weight_range {p : Int} (hp : 0<p) (w : Weight) : ReducedWeight p (reduced p w) :=
  ⟨rem_reduced hp _,rem_reduced hp _⟩

theorem merge_weight_range {p : Int} (hp : 0<p) (w u : Weight) : ReducedWeight p (mergeWeight p w u) :=
  ⟨rem_reduced hp _,rem_reduced hp _⟩

theorem insert_reduced {p : Int} (hp : 0<p) (w : Weight) {s : Key} (h : ReducedKey p s) :
    ReducedKey p (insert p w s) := by
  induction s with
  | nil =>
    intro v hv
    simp [insert] at hv
    subst v
    exact reduced_weight_range hp w
  | cons u us ih =>
    intro v hv
    simp only [insert] at hv
    split at hv
    · rcases List.mem_cons.mp hv with rfl | hm
      · exact merge_weight_range hp _ _
      · exact h v (by simp [hm])
    · split at hv
      · rcases List.mem_cons.mp hv with rfl | hm
        · exact reduced_weight_range hp _
        · exact h v hm
      · rcases List.mem_cons.mp hv with rfl | hm
        · exact h v (by simp)
        · exact ih (fun z hz => h z (by simp [hz])) v hm

theorem merge_reduced {p : Int} (hp : 0<p) (s : Key) {t : Key} (h : ReducedKey p t) :
    ReducedKey p (merge p s t) := by
  induction s with
  | nil => exact h
  | cons w ws ih => exact insert_reduced hp w ih

theorem clean_reduced {p : Int} {s : Key} (h : ReducedKey p s) : ReducedKey p (clean s) :=
  fun w hw => h w (List.mem_filter.mp hw).1

theorem without_reduced {p : Int} {s : Key} (h : ReducedKey p s) (x : Nat) :
    ReducedKey p (without x s) :=
  fun w hw => h w (List.mem_filter.mp hw).1

theorem add_key_reduced_keys {p : Int} {t : Term} {s : Sum}
    (ht : ReducedKey p t.1) (hs : ReducedKeys p s) : ReducedKeys p (addKey p t s) := by
  induction s with
  | nil =>
    intro u hu
    simp [addKey] at hu
    subst u
    exact ht
  | cons v vs ih =>
    intro u hu
    unfold addKey at hu
    split at hu
    next eq =>
      rcases List.mem_cons.mp hu with rfl | hm
      · exact hs v (by simp)
      · exact hs u (by simp [hm])
    next ne =>
      rcases List.mem_cons.mp hu with rfl | hm
      · exact hs u (by simp)
      · exact ih (fun z hz => hs z (by simp [hz])) u hm

theorem consolidate_reduced_keys {p : Int} {s : Sum} (h : ReducedKeys p s) :
    ReducedKeys p (consolidate p s) := by
  induction s with
  | nil => intro t ht; contradiction
  | cons t ts ih => exact add_key_reduced_keys (h t (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem compact_reduced_keys {p : Int} {s : Sum} (h : ReducedKeys p s) :
    ReducedKeys p (compact p s) := by
  have e : ReducedKeys p (s.map cleanTerm) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact clean_reduced (h u hu)
  exact fun t ht => consolidate_reduced_keys e t (List.mem_filter.mp ht).1

theorem add_key_reduced_coeffs {p : Int} (hp : 0<p) (t : Term) {s : Sum}
    (h : ReducedCoeffs p s) : ReducedCoeffs p (addKey p t s) := by
  induction s with
  | nil =>
    intro u hu
    simp [addKey] at hu
    subst u
    exact rem_reduced hp _
  | cons v vs ih =>
    intro u hu
    unfold addKey at hu
    split at hu
    · rcases List.mem_cons.mp hu with rfl | hm
      · exact rem_reduced hp _
      · exact h u (by simp [hm])
    · rcases List.mem_cons.mp hu with rfl | hm
      · exact h u (by simp)
      · exact ih (fun z hz => h z (by simp [hz])) u hm

theorem consolidate_reduced_coeffs {p : Int} (hp : 0<p) (s : Sum) :
    ReducedCoeffs p (consolidate p s) := by
  induction s with
  | nil => intro t ht; contradiction
  | cons t ts ih => exact add_key_reduced_coeffs hp t ih

theorem compact_reduced_coeffs {p : Int} (hp : 0<p) (s : Sum) :
    ReducedCoeffs p (compact p s) :=
  fun t ht => consolidate_reduced_coeffs hp _ t (List.mem_filter.mp ht).1

theorem pool_reduced_keys {p : Int} (hp : 0<p) (x : Nat) {t : Term} (u : Term)
    (h : ReducedKey p t.1) : ReducedKey p (poolAt p x t u).1 :=
  clean_reduced (insert_reduced hp _ (without_reduced h x))

theorem try_pair_reduced_keys {p : Int} (hp : 0<p) {t u v : Term}
    (h : tryPair p t u=some v) (ht : ReducedKey p t.1) : ReducedKey p v.1 := by
  unfold tryPair at h
  cases e : (candidates t u).find? (fun x => without x t.1==without x u.1) with
  | none => rw [e] at h; contradiction
  | some x =>
    rw [e] at h
    have eq := Option.some.inj h
    subst v
    exact pool_reduced_keys hp x u ht

theorem pull_reduced_keys {p : Int} (hp : 0<p) {t v : Term} {s rest : Sum}
    (h : pull p t s=some (v,rest)) (ht : ReducedKey p t.1) (hs : ReducedKeys p s) :
    ReducedKey p v.1 ∧ ReducedKeys p rest := by
  induction s generalizing v rest with
  | nil => contradiction
  | cons u us ih =>
    unfold pull at h
    cases e : tryPair p t u with
    | some z =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨try_pair_reduced_keys hp e ht,fun a ha => hs a (by simp [ha])⟩
    | none =>
      cases e' : pull p t us with
      | none => simp [e,e'] at h
      | some z =>
        obtain ⟨z,tail⟩ := z
        simp only [e,e',Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨a,b⟩ := ih e' (fun q hq => hs q (by simp [hq]))
        refine ⟨a,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact hs q (by simp)
        · exact b q hm

theorem merge_once_reduced_keys {p : Int} (hp : 0<p) {s t : Sum} (e : mergeOnce p s=some t)
    (h : ReducedKeys p s) : ReducedKeys p t := by
  induction s generalizing t with
  | nil => contradiction
  | cons u us ih =>
    unfold mergeOnce at e
    cases z : pull p u us with
    | some pair =>
      obtain ⟨v,rest⟩ := pair
      simp only [z,Option.some.injEq] at e
      subst t
      obtain ⟨a,b⟩ := pull_reduced_keys hp z (h u (by simp)) (fun q hq => h q (by simp [hq]))
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · exact a
      · exact b q hm
    | none =>
      cases z' : mergeOnce p us with
      | none => simp [z,z'] at e
      | some tail =>
        simp only [z,z',Option.map_some,Option.some.injEq] at e
        subst t
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact h q (by simp)
        · exact ih z' (fun a ha => h a (by simp [ha])) q hm

theorem compress_loop_reduced_keys {p : Int} (hp : 0<p) (fuel : Nat) {s : Sum} (h : ReducedKeys p s) :
    ReducedKeys p (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold compressLoop
    split
    next => exact h
    next t e => exact ih (compact_reduced_keys (merge_once_reduced_keys hp e h))

theorem compress_reduced_keys {p : Int} (hp : 0<p) {s : Sum} (h : ReducedKeys p s) :
    ReducedKeys p (compress p s) := compress_loop_reduced_keys hp _ (compact_reduced_keys h)

theorem compress_loop_reduced_coeffs {p : Int} (hp : 0<p) (fuel : Nat) {s : Sum}
    (h : ReducedCoeffs p s) : ReducedCoeffs p (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold compressLoop
    split
    next => exact h
    next t e => exact ih (compact_reduced_coeffs hp t)

theorem compress_reduced_coeffs {p : Int} (hp : 0<p) (s : Sum) :
    ReducedCoeffs p (compress p s) := compress_loop_reduced_coeffs hp _ (compact_reduced_coeffs hp s)

theorem lift_reduced_keys {p : Int} (hp : 0<p) (s : RankCube.Sum) : ReducedKeys p (lift p s) := by
  apply compress_reduced_keys hp
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact clean_reduced (merge_reduced hp (liftKey u.1) (by intro w hw; contradiction))

theorem mul_reduced_keys {p : Int} (hp : 0<p) {s t : Sum} (h : ReducedKeys p t) :
    ReducedKeys p (mul p s t) := by
  apply compress_reduced_keys hp
  intro v hv
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact clean_reduced (merge_reduced hp a.1 (h b hb))

theorem restrict_reduced_keys {p : Int} (hp : 0<p) {x : Nat} {b : Bool} {s : Sum} (h : ReducedKeys p s) :
    ReducedKeys p (restrict p x b s) := by
  apply compress_reduced_keys hp
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact without_reduced (h u hu) x

theorem add_reduced_keys {p : Int} (hp : 0<p) {s t : Sum}
    (h : ReducedKeys p s) (k : ReducedKeys p t) : ReducedKeys p (add p s t) := by
  apply compress_reduced_keys hp
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact k a ha

theorem one_reduced_keys {p : Int} (hp : 0<p) : ReducedKeys p (one p) := by
  apply compress_reduced_keys hp
  intro t ht
  simp at ht
  subst t
  intro w hw
  contradiction

def Factor.Reduced (p : Int) : Factor → Prop
  | .clause _ => True
  | .sum s => ReducedKeys p s ∧ ReducedCoeffs p s

theorem condition_reduced_keys {p : Int} (hp : 0<p) (x : Nat) (b : Bool)
    {t : Factor} (h : t.Reduced p) : ReducedKeys p (condition p x b t) := by
  cases t with
  | clause c => exact lift_reduced_keys hp _
  | sum s => exact restrict_reduced_keys hp h.1

theorem branch_reduced_keys {p : Int} (hp : 0<p) (x : Nat) (b : Bool) (fs : List Factor)
    (h : ∀ t∈fs,t.Reduced p) : ReducedKeys p (branch p x b fs) := by
  induction fs with
  | nil => exact one_reduced_keys hp
  | cons t ts ih =>
    simp only [branch]
    split
    · intro a ha; contradiction
    · exact mul_reduced_keys hp (ih (fun q hq => h q (by simp [hq])))

theorem project_reduced {p : Int} (hp : 0<p) (x : Nat) (fs : List Factor)
    (h : ∀ t∈fs,t.Reduced p) : (Factor.sum (project p x fs)).Reduced p :=
  ⟨add_reduced_keys hp (branch_reduced_keys hp x false fs h) (branch_reduced_keys hp x true fs h),
    compress_reduced_coeffs hp _⟩

theorem step_reduced {p : Int} (hp : 0<p) (x : Nat) {fs : List Factor} (h : ∀ t∈fs,t.Reduced p) :
    ∀ t∈step p x fs,t.Reduced p := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | hm
  · exact project_reduced hp x _ (fun u hu => h u (List.mem_filter.mp hu).1)
  · exact h t (List.mem_filter.mp hm).1

theorem eliminate_reduced {p : Int} (hp : 0<p) (xs : List Nat) {fs : List Factor}
    (h : ∀ t∈fs,t.Reduced p) : ∀ t∈eliminate p xs fs,t.Reduced p := by
  induction xs generalizing fs with
  | nil => exact h
  | cons x xs ih => exact ih (step_reduced hp x h)

theorem compile_reduced (p : Int) (f : Formula) : ∀ t∈compile f,t.Reduced p := by
  intro t ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  trivial

theorem small_eliminate_weights {n i : Nat} (hi : i≤n) (xs : List Nat) (f : Formula)
    {s : Sum} (hs : Factor.sum s∈eliminate (smallModulus n i) xs (compile f))
    {t : Term} (ht : t∈s) {w : Weight} (hw : w∈t.1) :
    0≤w.lo ∧ w.lo<4*(↑n : Int)+3 ∧ 0≤w.hi ∧ w.hi<4*(↑n : Int)+3 := by
  have h := eliminate_reduced (small_modulus_pos n i) xs (compile_reduced _ f) _ hs
  have e := h.1 t ht w hw
  have b := small_modulus_bound hi
  exact ⟨e.1.1,Int.lt_of_lt_of_le e.1.2 b,e.2.1,Int.lt_of_lt_of_le e.2.2 b⟩

end PvsNP.CNF.UnaryWeight
