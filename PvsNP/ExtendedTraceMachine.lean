import PvsNP.ExtendedTraceBuild
import PvsNP.Complement

/-! The actual polynomially clocked verifier for the extended
static certificates also handles malformed original CNF words.
Only the hypothesis of universally short extended-resolution
proofs is needed for conditional NP membership of UNSAT. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open PolyBounds

def verifyComplement (x w : Bits) : Bool :=
  if (Decode.decodeFormula x).isSome then verify x w else true

theorem complement_sound {x w : Bits} (h : verifyComplement x w=true) :
    ¬LanguageOfCNF x := by
  cases e : Decode.decodeFormula x with
  | none =>
    intro sat
    obtain ⟨f,rfl,_⟩ := (language_exact x).mp sat
    rw [Decode.decode_formulaCode] at e
    contradiction
  | some f =>
    have ex := Decode.decode_sound e
    have hc : verify x w=true := by simpa [verifyComplement,e] using h
    rw [←ex] at hc
    rw [←ex,language_iff_sat]
    exact sound_canonical hc

theorem complement_complete {x : Bits} (h : ¬LanguageOfCNF x) :
    ∃ w,verifyComplement x w=true := by
  cases e : Decode.decodeFormula x with
  | none => exact ⟨[],by simp [verifyComplement,e]⟩
  | some f =>
    have ex := Decode.decode_sound e
    rw [←ex,language_iff_sat] at h
    obtain ⟨w,ok⟩ := (static_iff_unsat f).mpr h
    exact ⟨w,by rw [←ex]; simp [verifyComplement,Decode.decode_formulaCode,ok]⟩

theorem complement_iff (x : Bits) :
    (∃ w,verifyComplement x w=true) ↔ ¬LanguageOfCNF x :=
  ⟨fun ⟨_,h⟩ => complement_sound h,complement_complete⟩

theorem complement_machine :
    ∃ (m : Machine) (p : Bound),∀ x w,
      m.eval x w (p.atSize (x.length+w.length))=some (verifyComplement x w) := by
  obtain ⟨m,p,e⟩ := machine
  let q : Bound := ⟨p.c+2,max 1 p.k⟩
  refine ⟨ResolutionProof.Trace.combined m,q,fun x w => ?_⟩
  let n := x.length+w.length
  have a : n+1≤(n+1)^max 1 p.k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left 1 p.k)
  have b := Nat.mul_le_mul_left p.c (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right 1 p.k))
  have bound : 2*x.length+2+p.atSize n≤q.atSize n := by
    change 2*x.length+2+p.c*(n+1)^p.k≤(p.c+2)*(n+1)^max 1 p.k
    rw [Nat.add_mul]
    dsimp [n] at a b ⊢
    omega
  have exactRun : (ResolutionProof.Trace.combined m).eval x w (2*x.length+2+p.atSize n)=
      some (verifyComplement x w) := by
    rw [ResolutionProof.Trace.combined_eval,e]
    cases h : Decode.decodeFormula x <;> simp [verifyComplement,h]
  exact (ResolutionProof.Trace.combined m).run_mono x w bound _ _ exactRun

theorem machine_certificate_relation :
    ∃ (m : Machine) (p : Bound),Total m p ∧
      ∀ x,¬LanguageOfCNF x ↔ ∃ w : Bits,
        m.eval x w (p.atSize (x.length+w.length))=some true := by
  obtain ⟨m,p,e⟩ := complement_machine
  refine ⟨m,p,fun x w => ⟨_,e x w⟩,?_⟩
  intro x
  rw [←complement_iff x]
  constructor
  · rintro ⟨w,yes⟩
    exact ⟨w,(e x w).trans (congrArg some yes)⟩
  · rintro ⟨w,yes⟩
    exact ⟨w,Option.some.inj ((e x w).symm.trans yes)⟩

theorem augmented_cap_mono {a b : Nat} (h : a≤b) : augmentedCap a≤augmentedCap b := by
  unfold augmentedCap
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem inner_cap_mono {a b : Nat} (h : a≤b) : innerCap a≤innerCap b := by
  unfold innerCap
  apply ResolutionProof.Trace.traceCap_mono
  have p := Nat.mul_le_mul_left 2 (augmented_cap_mono h)
  have q : a*(13*a+3)≤b*(13*b+3) := Nat.mul_le_mul h (by omega)
  omega

theorem extended_trace_cap_mono {a b : Nat} (h : a≤b) : extendedTraceCap a≤extendedTraceCap b := by
  have p : 4*(a+16)*a≤4*(b+16)*b := Nat.mul_le_mul (by omega) h
  have q := inner_cap_mono h
  unfold extendedTraceCap
  omega

theorem complement_inNP_of_short (size : Bound)
    (short : ∀ x,¬LanguageOfCNF x→∃ w : Bits,w.length≤size.atSize x.length ∧ verifyComplement x w=true) :
    InNP (fun x => ¬LanguageOfCNF x) := by
  obtain ⟨m,p,eq⟩ := complement_machine
  refine ⟨size,m,p,fun x w => ⟨_,eq x w⟩,?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨w,len,ok⟩ := short x h
    exact ⟨w,len,(eq x w).trans (congrArg some ok)⟩
  · rintro ⟨w,_,h⟩
    exact complement_sound (Option.some.inj ((eq x w).symm.trans h))

/-- No ordinary-resolution lower bound is assumed. If every
unsatisfiable CNF has a polynomial-length actual extended-resolution
word, the concrete SAT complement belongs to NP. The checking
clock and certificate conversion are unconditional. -/
theorem complement_inNP_of_extended_short (size : Bound)
    (short : ∀ f : Formula,¬Satisfiable f→∃ word : Bits,
      ExtendedResolution.verifyWord f word=true ∧ word.length≤size.atSize (formulaCode f).length) :
    InNP (fun x => ¬LanguageOfCNF x) := by
  let Q := fun n => n+size.atSize n
  have qpoly : Poly Q := add identity (ofBound size)
  obtain ⟨b,hb⟩ := comp extended_trace_cap_poly qpoly
  apply complement_inNP_of_short b
  intro x h
  cases e : Decode.decodeFormula x with
  | none => exact ⟨[],Nat.zero_le _,by simp [verifyComplement,e]⟩
  | some f =>
    have ex := Decode.decode_sound e
    have unsat : ¬Satisfiable f := by rwa [←ex,language_iff_sat] at h
    obtain ⟨source,ok,l⟩ := short f unsat
    obtain ⟨w,checked,len⟩ := convert_extended_word ok
    refine ⟨w,?_,?_⟩
    · rw [ex] at len l
      exact Nat.le_trans len (Nat.le_trans (extended_trace_cap_mono
        (Nat.add_le_add_left l _)) (hb x.length))
    · simpa [verifyComplement,e,ex] using checked

theorem cnf_inCoNP_of_extended_short (size : Bound)
    (short : ∀ f : Formula,¬Satisfiable f→∃ word : Bits,
      ExtendedResolution.verifyWord f word=true ∧ word.length≤size.atSize (formulaCode f).length) :
    InCoNP LanguageOfCNF :=
  complement_inNP_of_extended_short size short

end PvsNP.CNF.ExtendedResolution.Trace
