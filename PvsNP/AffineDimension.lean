import PvsNP.AffinePartition

/-! Dimension is a strict rank function for inclusion of nonempty
affine model sets. This proves completeness of codimension-one
subtraction, in addition to the executable partition guard. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words)

def models (n : Nat) (s : Space) : List Bits :=
  (words n).filter (systemTest s.basis)

def Included (n : Nat) (s t : Space) : Prop :=
  ∀ a : Bits,a.length=n → Model s.basis a → Model t.basis a

theorem mem_models (n : Nat) (s : Space) (a : Bits) :
    a∈models n s ↔ a.length=n ∧ Model s.basis a := by
  unfold models
  rw [List.mem_filter,system_test_exact]
  constructor
  · rintro ⟨hw,m⟩
    exact ⟨ParityProjection.word_length hw,m⟩
  · rintro ⟨len,m⟩
    exact ⟨by rw [←len]; exact InterfaceTable.mem_words a,m⟩

theorem models_length {n : Nat} {s : Space} (h : s.Valid n) :
    (models n s).length=2^s.key.free := by
  rw [models,←model_count_exact h.1,space_model_count h]

theorem models_nodup (n : Nat) (s : Space) : (models n s).Nodup :=
  (ParityProjection.words_nodup n).filter _

theorem dimension_le {n : Nat} {s t : Space} (hs : s.Valid n) (ht : t.Valid n)
    (h : Included n s t) : s.key.free≤t.key.free := by
  have sub : models n s⊆models n t := by
    intro a ha
    obtain ⟨len,m⟩ := (mem_models n s a).mp ha
    exact (mem_models n t a).mpr ⟨len,h a len m⟩
  have le := (models_nodup n s).length_le_of_subset sub
  rw [models_length hs,models_length ht] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le

theorem dimension_lt {n : Nat} {s t : Space} (hs : s.Valid n) (ht : t.Valid n)
    (h : Included n s t) {a : Bits} (len : a.length=n)
    (m : Model t.basis a) (no : ¬Model s.basis a) : s.key.free<t.key.free := by
  have sub : a::models n s⊆models n t := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (mem_models n t _).mpr ⟨len,m⟩
    · obtain ⟨l,mm⟩ := (mem_models n s b).mp hb
      exact (mem_models n t b).mpr ⟨l,h b l mm⟩
  have nd : (a::models n s).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun mem => no ((mem_models n s a).mp mem).2,models_nodup n s⟩
  have le := nd.length_le_of_subset sub
  simp only [List.length_cons,models_length hs,models_length ht] at le
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)

theorem dimension_equal_key {n : Nat} {s t : Space} (hs : s.Valid n) (ht : t.Valid n)
    (h : Included n s t) (dim : s.key.free=t.key.free) : s.key=t.key := by
  have eq : Equiv n s.basis t.basis := by
    intro a len
    refine ⟨h a len,?_⟩
    intro m
    apply Classical.byContradiction
    intro no
    have lt := dimension_lt hs ht h len m no
    omega
  have e := (canonical_iff hs.1 ht.1).mpr eq
  rw [hs.2,ht.2] at e
  exact Option.some.inj e

theorem valid_has_model {n : Nat} {s : Space} (h : s.Valid n) :
    ∃ a : Bits,a.length=n ∧ Model s.basis a := by
  let w := List.replicate s.key.free false
  exact ⟨s.key.run w,key_run_model h w (by simp [w])⟩

theorem intersect_model_exact {n : Nat} {s : Space} {rs : System} {a : Bits}
    (hs : s.Valid n) (hr : Bounded n rs) (len : a.length=n)
    (m : Model s.basis a) (mr : Model rs a) :
    ∃ t,intersect n s rs=some t ∧ Model t.basis a := by
  have ev := intersect_exact hs hr len
  rw [(system_test_exact _ _).mpr m,(system_test_exact _ _).mpr mr] at ev
  cases e : intersect n s rs with
  | none => rw [e] at ev; contradiction
  | some t =>
    rw [e] at ev
    exact ⟨t,rfl,(system_test_exact _ _).mp ev⟩

theorem cut_model {n : Nat} {s t : Space} {r : Row}
    (hs : s.Valid n) (hr : r.1.length≤n) (e : intersect n s [r]=some t) :
    ∀ a : Bits,a.length=n → (Model t.basis a ↔ Model s.basis a ∧ Holds r a) := by
  intro a len
  have ev := intersect_exact hs (singleton_bounded hr) len
  rw [e] at ev
  change systemTest t.basis a=(systemTest s.basis a && systemTest [r] a) at ev
  rw [←system_test_exact t.basis a,ev,Bool.and_eq_true,system_test_exact,system_test_exact]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,h r (by simp)⟩
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    intro u hu
    have eu : u=r := by simpa using hu
    subst u
    exact h

theorem singleton_model {r : Row} {a : Bits} (h : Holds r a) : Model [r] a := by
  intro u hu
  have e : u=r := by simpa using hu
  subst u
  exact h

theorem complement_holds (r : Row) (a : Bits) : Holds (complementRow r) a ↔ ¬Holds r a := by
  unfold Holds complementRow
  change dot r.1 a= !r.2 ↔ ¬dot r.1 a=r.2
  cases dot r.1 a <;> cases r.2 <;> decide

/-- Every codimension-one inclusion is recognized by difference.
The key guard needs no sampled assignments and is not a heuristic
restriction of completeness for this class. -/
theorem difference_complete {n : Nat} {p q : Space}
    (hp : p.Valid n) (hq : q.Valid n) (sub : Included n q p)
    (dim : p.key.free=q.key.free+1) : ∃ t,difference n p q=some t := by
  unfold difference
  simp only [dim,beq_self_eq_true,ite_true]
  cases er : q.basis.find? (fun r => !impliedRow p r) with
  | none =>
    have back : Included n p q := by
      intro a len m r hr
      have e := List.find?_eq_none.mp er r hr
      have yes : impliedRow p r=true := by cases h : impliedRow p r <;> simp_all
      exact implied_row_sound hp len m yes
    have le := dimension_le hp hq back
    omega
  | some r =>
    have mem : r∈q.basis := List.mem_of_find?_eq_some er
    have rb := hq.1 r mem
    have nonimp : impliedRow p r=false := by simpa using List.find?_some er
    obtain ⟨a,len,mq⟩ := valid_has_model hq
    obtain ⟨u,eu,mu⟩ := intersect_model_exact hp (singleton_bounded rb) len
      (sub a len mq) (singleton_model (mq r mem))
    have hu := intersect_valid hp (singleton_bounded rb) eu
    have uSub : Included n u p := fun w wl m => ((cut_model hp rb eu w wl).mp m).1
    have qSub : Included n q u := fun w wl m => (cut_model hp rb eu w wl).mpr ⟨sub w wl m,m r mem⟩
    have witness : ∃ w : Bits,w.length=n ∧ Model p.basis w ∧ ¬Holds r w := by
      apply Classical.byContradiction
      intro no
      have yes : impliedRow p r=true := (implied_row_iff hp).mpr (fun w wl m => by
        apply Classical.byContradiction
        intro bad
        exact no ⟨w,wl,m,bad⟩)
      rw [nonimp] at yes
      contradiction
    obtain ⟨b,bl,mb,notr⟩ := witness
    have notu : ¬Model u.basis b := fun m => notr ((cut_model hp rb eu b bl).mp m).2
    have lt := dimension_lt hu hp uSub bl mb notu
    have le := dimension_le hq hu qSub
    have same := dimension_equal_key hq hu qSub (by omega)
    obtain ⟨t,et,mt⟩ := intersect_model_exact hp (complement_bounded rb) bl mb
      (singleton_model ((complement_holds r b).mpr notr))
    exact ⟨t,by simp [eu,matchesSpace,same.symm,et]⟩

end PvsNP.CNF.Affine
