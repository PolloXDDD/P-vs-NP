import PvsNP.AlphabetMachine

/-! A finite work alphabet can be stored on a finite set of
binary-plus-blank tracks. The all-blank track word represents the
source blank, so no input-dependent initialization is needed. -/
set_option autoImplicit false
namespace PvsNP.Simulation.AlphabetTracks
variable {A R : Type}

structure Codec (A R : Type) (blank : A) where
  encode : A → R → Symbol
  decode : (R → Symbol) → A
  inverse : ∀ a,decode (encode a)=a
  blank_code : ∀ j,encode blank j=none

open Classical in
noncomputable def oneHot [Listed A] (blank a : A) : Fin (Listed.all A).length → Symbol :=
  fun j => if a=blank then none else if j=Listed.number a then some true else none

theorem one_hot_blank [Listed A] (blank : A) (j : Fin (Listed.all A).length) :
    oneHot blank blank j=none := by simp [oneHot]

theorem one_hot_injective [Listed A] (blank : A) {a b : A}
    (e : oneHot blank a=oneHot blank b) : a=b := by
  classical
  by_cases ha : a=blank
  · by_cases hb : b=blank
    · exact ha.trans hb.symm
    · have h := congrFun e (Listed.number b)
      simp [oneHot,ha,hb] at h
  · by_cases hb : b=blank
    · have h := congrFun e (Listed.number a)
      simp [oneHot,ha,hb] at h
    · have h := congrFun e (Listed.number a)
      by_cases eq : Listed.number a=Listed.number b
      · exact (Listed.get_number a).symm.trans ((congrArg ((Listed.all A).get) eq).trans (Listed.get_number b))
      · simp [oneHot,ha,hb,eq] at h

open Classical in
noncomputable def decodeOneHot [Listed A] (blank : A) (w : Fin (Listed.all A).length → Symbol) : A :=
  if h : ∃ a : A,oneHot blank a=w then Classical.choose h else blank

theorem decode_one_hot [Listed A] (blank a : A) :
    decodeOneHot blank (oneHot blank a)=a := by
  classical
  unfold decodeOneHot
  have e : ∃ b : A,oneHot blank b=oneHot blank a := ⟨a,rfl⟩
  rw [dite_eq_left e]
  exact one_hot_injective blank (Classical.choose_spec e)

noncomputable def finiteCodec [Listed A] (blank : A) : Codec A (Fin (Listed.all A).length) blank :=
  ⟨oneHot blank,decodeOneHot blank,decode_one_hot blank,one_hot_blank blank⟩

end PvsNP.Simulation.AlphabetTracks
