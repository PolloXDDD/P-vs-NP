import PvsNP.UnaryElimination

/-! Unique sorted variable indices justify the linear first-difference
candidate search. All generated keys preserve this invariant. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight

def Canonical (s : Key) : Prop := s.Pairwise (fun a b => a.index<b.index)

theorem insert_index {p : Int} {w v : Weight} {s : Key} (h : v∈insert p w s) :
    v.index=w.index ∨ ∃ u∈s,v.index=u.index := by
  induction s with
  | nil =>
    simp [insert] at h
    subst v
    exact Or.inl rfl
  | cons u us ih =>
    simp only [insert] at h
    split at h
    next eq =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr ⟨v,by simp [hm],rfl⟩
    next ne =>
      split at h
      · rcases List.mem_cons.mp h with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr ⟨v,hm,rfl⟩
      · rcases List.mem_cons.mp h with rfl | hm
        · exact Or.inr ⟨v,by simp,rfl⟩
        · rcases ih hm with e | ⟨z,hz,e⟩
          · exact Or.inl e
          · exact Or.inr ⟨z,by simp [hz],e⟩

theorem insert_canonical (p : Int) (w : Weight) {s : Key} (h : Canonical s) :
    Canonical (insert p w s) := by
  induction s with
  | nil => simp [insert,Canonical]
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    simp only [insert]
    split
    next eq =>
      apply List.pairwise_cons.mpr
      exact ⟨fun v hv => by change w.index<v.index; rw [eq]; exact head v hv,tail⟩
    next ne =>
      split
      next lt =>
        apply List.pairwise_cons.mpr
        refine ⟨?_,h⟩
        intro v hv
        change w.index<v.index
        rcases List.mem_cons.mp hv with rfl | hv
        · exact lt
        · exact Nat.lt_trans lt (head v hv)
      next ge =>
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih tail⟩
        intro v hv
        rcases insert_index hv with eq | ⟨z,hz,eq⟩
        · rw [eq]
          omega
        · rw [eq]
          exact head z hz

theorem merge_canonical (p : Int) (s : Key) {t : Key} (h : Canonical t) :
    Canonical (merge p s t) := by
  induction s with
  | nil => exact h
  | cons w ws ih => exact insert_canonical p w ih

theorem clean_canonical {s : Key} (h : Canonical s) : Canonical (clean s) :=
  h.filter _

theorem without_canonical {s : Key} (h : Canonical s) (x : Nat) : Canonical (without x s) :=
  h.filter _

theorem without_cons_same {w : Weight} {s : Key} {x : Nat} (h : w.index=x) :
    without x (w::s)=without x s := by simp [without,h]
theorem without_cons_other {w : Weight} {s : Key} {x : Nat} (h : w.index≠x) :
    without x (w::s)=w::without x s := by simp [without,h]

theorem without_of_absent {s : Key} {x : Nat} (h : ∀ w∈s,w.index≠x) : without x s=s := by
  apply List.filter_eq_self.mpr
  intro w hw
  simp [h w hw]

/-- If removing one variable makes two distinct canonical keys equal,
the first difference identifies exactly that variable. -/
theorem first_diff_complete {s t : Key} {x : Nat} (hs : Canonical s) (ht : Canonical t)
    (hne : s≠t) (eq : without x s=without x t) : firstDiff s t=some x := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => contradiction
    | cons u us =>
      by_cases e : u.index=x
      · simp [firstDiff,e]
      · rw [without_cons_other e] at eq
        contradiction
  | cons w ws ih =>
    cases t with
    | nil =>
      by_cases e : w.index=x
      · simp [firstDiff,e]
      · rw [without_cons_other e] at eq
        contradiction
    | cons u us =>
      obtain ⟨wh,wt⟩ := List.pairwise_cons.mp hs
      obtain ⟨uh,ut⟩ := List.pairwise_cons.mp ht
      by_cases same : w=u
      · subst u
        have ne : ws≠us := fun h => hne (congrArg (w::·) h)
        have rest : without x ws=without x us := by
          by_cases e : w.index=x
          · rwa [without_cons_same e,without_cons_same e] at eq
          · rw [without_cons_other e,without_cons_other e] at eq
            exact (List.cons.inj eq).2
        simp only [firstDiff,ite_true]
        exact ih wt ut ne rest
      · simp only [firstDiff,same,ite_false]
        by_cases wx : w.index=x
        · by_cases ux : u.index=x
          · simp [wx,ux]
          · rw [without_cons_same wx,without_cons_other ux] at eq
            have h : u∈without x ws := by rw [eq]; simp
            have le := wh u (List.mem_filter.mp h).1
            rw [wx] at le
            simp [wx,Nat.min_eq_left (Nat.le_of_lt le)]
        · by_cases ux : u.index=x
          · rw [without_cons_other wx,without_cons_same ux] at eq
            have h : w∈without x us := by rw [←eq]; simp
            have le := uh w (List.mem_filter.mp h).1
            rw [ux] at le
            simp [ux,Nat.min_eq_right (Nat.le_of_lt le)]
          · rw [without_cons_other wx,without_cons_other ux] at eq
            exact False.elim (same (List.cons.inj eq).1)

theorem try_pair_complete {p : Int} {t u : Term} {x : Nat}
    (ht : Canonical t.1) (hu : Canonical u.1) (ne : t.1≠u.1)
    (eq : without x t.1=without x u.1) :
    tryPair p t u=some (poolAt p x t u) := by
  have e := first_diff_complete ht hu ne eq
  simp [tryPair,candidates,e,eq]

theorem pool_canonical (p : Int) (x : Nat) {t : Term} (u : Term) (h : Canonical t.1) :
    Canonical (poolAt p x t u).1 :=
  clean_canonical (insert_canonical p _ (without_canonical h x))

theorem try_pair_canonical {p : Int} {t u v : Term}
    (h : tryPair p t u=some v) (ht : Canonical t.1) : Canonical v.1 := by
  unfold tryPair at h
  cases e : (candidates t u).find? (fun x => without x t.1==without x u.1) with
  | none => rw [e] at h; contradiction
  | some x =>
    rw [e] at h
    have eq := Option.some.inj h
    subst v
    exact pool_canonical p x u ht

def AllCanonical (s : Sum) : Prop := ∀ t∈s,Canonical t.1

theorem add_key_canonical {p : Int} {t : Term} {s : Sum}
    (ht : Canonical t.1) (hs : AllCanonical s) : AllCanonical (addKey p t s) := by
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
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hs v (by simp)
      · exact hs u (by simp [hu])
    next ne =>
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hs u (by simp)
      · exact ih (fun z hz => hs z (by simp [hz])) u hu

theorem consolidate_canonical {p : Int} {s : Sum} (h : AllCanonical s) :
    AllCanonical (consolidate p s) := by
  induction s with
  | nil => intro t ht; contradiction
  | cons t ts ih => exact add_key_canonical (h t (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem compact_canonical {p : Int} {s : Sum} (h : AllCanonical s) :
    AllCanonical (compact p s) := by
  have e : AllCanonical (s.map cleanTerm) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact clean_canonical (h u hu)
  exact fun t ht => consolidate_canonical e t (List.mem_filter.mp ht).1

theorem pull_canonical {p : Int} {t v : Term} {s rest : Sum}
    (h : pull p t s=some (v,rest)) (ht : Canonical t.1) (hs : AllCanonical s) :
    Canonical v.1 ∧ AllCanonical rest := by
  induction s generalizing v rest with
  | nil => contradiction
  | cons u us ih =>
    unfold pull at h
    cases e : tryPair p t u with
    | some z =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨try_pair_canonical e ht,fun a ha => hs a (by simp [ha])⟩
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

theorem merge_once_canonical {p : Int} {s t : Sum} (e : mergeOnce p s=some t)
    (h : AllCanonical s) : AllCanonical t := by
  induction s generalizing t with
  | nil => contradiction
  | cons u us ih =>
    unfold mergeOnce at e
    cases z : pull p u us with
    | some pair =>
      obtain ⟨v,rest⟩ := pair
      simp only [z,Option.some.injEq] at e
      subst t
      obtain ⟨a,b⟩ := pull_canonical z (h u (by simp)) (fun q hq => h q (by simp [hq]))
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

theorem compress_loop_canonical (p : Int) (fuel : Nat) {s : Sum} (h : AllCanonical s) :
    AllCanonical (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold compressLoop
    split
    next => exact h
    next t e => exact ih (compact_canonical (merge_once_canonical e h))

theorem compress_canonical {p : Int} {s : Sum} (h : AllCanonical s) :
    AllCanonical (compress p s) := compress_loop_canonical p _ (compact_canonical h)

theorem mul_canonical {p : Int} {s t : Sum} (h : AllCanonical t) : AllCanonical (mul p s t) := by
  apply compress_canonical
  intro v hv
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact clean_canonical (merge_canonical p a.1 (h b hb))

theorem restrict_canonical {p : Int} {x : Nat} {b : Bool} {s : Sum} (h : AllCanonical s) :
    AllCanonical (restrict p x b s) := by
  apply compress_canonical
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact without_canonical (h u hu) x

theorem lift_canonical (p : Int) (s : RankCube.Sum) : AllCanonical (lift p s) := by
  apply compress_canonical
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact clean_canonical (merge_canonical p (liftKey u.1) List.Pairwise.nil)

theorem add_canonical {p : Int} {s t : Sum} (h : AllCanonical s) (k : AllCanonical t) :
    AllCanonical (add p s t) := by
  apply compress_canonical
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact k a ha

theorem one_canonical (p : Int) : AllCanonical (one p) := by
  apply compress_canonical
  intro t ht
  simp at ht
  subst t
  exact List.Pairwise.nil

def Factor.Canonical : Factor → Prop
  | .clause _ => True
  | .sum s => AllCanonical s

theorem condition_canonical (p : Int) (x : Nat) (b : Bool) {t : Factor} (h : t.Canonical) :
    AllCanonical (condition p x b t) := by
  cases t with
  | clause c => exact lift_canonical p _
  | sum s => exact restrict_canonical h

theorem branch_canonical (p : Int) (x : Nat) (b : Bool) (fs : List Factor)
    (h : ∀ t∈fs,t.Canonical) : AllCanonical (branch p x b fs) := by
  induction fs with
  | nil => exact one_canonical p
  | cons t ts ih =>
    simp only [branch]
    split
    · intro a ha; contradiction
    · exact mul_canonical (ih (fun q hq => h q (by simp [hq])))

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

theorem pull_none {p : Int} {t : Term} {s : Sum} (h : pull p t s=none) :
    ∀ u∈s,tryPair p t u=none := by
  induction s with
  | nil => intro u hu; contradiction
  | cons v vs ih =>
    unfold pull at h
    cases e : tryPair p t v with
    | some z => simp [e] at h
    | none =>
      cases q : pull p t vs with
      | some z => obtain ⟨a,b⟩ := z; simp [e,q] at h
      | none =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hm
        · exact e
        · exact ih q u hm

theorem merge_once_none {p : Int} {s : Sum} (h : mergeOnce p s=none) :
    s.Pairwise (fun t u => tryPair p t u=none) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons t ts ih =>
    unfold mergeOnce at h
    cases e : pull p t ts with
    | some z => obtain ⟨a,b⟩ := z; simp [e] at h
    | none =>
      cases q : mergeOnce p ts with
      | some z => simp [e,q] at h
      | none => exact List.pairwise_cons.mpr ⟨pull_none e,ih q⟩

theorem compressed_no_pool (p : Int) (s : Sum) :
    (compress p s).Pairwise (fun t u => tryPair p t u=none) :=
  merge_once_none (compress_fixed p s)

theorem compressed_canonical_no_single_difference {p : Int} {s : Sum}
    (h : AllCanonical s) :
    (compress p s).Pairwise (fun t u => t.1≠u.1 → ∀ x,without x t.1≠without x u.1) := by
  have c := compress_canonical (p := p) h
  apply (compressed_no_pool p s).imp_of_mem
  intro t u ht hu no ne x eq
  have yes := try_pair_complete (p := p) (c t ht) (c u hu) ne eq
  rw [no] at yes
  contradiction

end PvsNP.CNF.UnaryWeight
