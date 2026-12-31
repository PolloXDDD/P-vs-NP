import PvsNP.CNFSyntaxMachine
import PvsNP.ResolutionGenerate

/-! The certificate relation is now defined on arbitrary input
bit words, including malformed words outside the SAT language.
No bound on the existence of short certificates is assumed. -/
set_option autoImplicit false
namespace PvsNP.CNF
open Decode

def Canonical (x : Bits) : Prop := ∃ f : Formula,x=formulaCode f

theorem canonical_decode (x : Bits) : Canonical x ↔ (decodeFormula x).isSome=true := by
  constructor
  · rintro ⟨f,rfl⟩
    simp [decode_formulaCode]
  · intro h
    cases e : decodeFormula x with
    | none => simp [e] at h
    | some f => exact ⟨f,(decode_sound e).symm⟩

theorem canonical_inP : InP Canonical := by
  refine ⟨Syntax.machine,⟨1,1⟩,fun x => ?_⟩
  exact ⟨(decodeFormula x).isSome,by simpa [Bound.atSize] using Syntax.machine_eval x [],
    canonical_decode x⟩

theorem formula_code_injective {f g : Formula} (e : formulaCode f=formulaCode g) : f=g := by
  have h := congrArg decodeFormula e
  rw [decode_formulaCode,decode_formulaCode] at h
  exact Option.some.inj h

namespace ResolutionProof

def verifyComplement (x w : Bits) : Bool :=
  match decodeFormula x with
  | none => true
  | some f => verifyWord f w

theorem complement_sound {x w : Bits} (h : verifyComplement x w=true) : ¬LanguageOfCNF x := by
  cases e : decodeFormula x with
  | none =>
    intro sat
    obtain ⟨f,rfl,_⟩ := (language_exact x).mp sat
    rw [decode_formulaCode] at e
    contradiction
  | some f =>
    have unsat : ¬Satisfiable f := word_sound (by simpa [verifyComplement,e] using h)
    have ex := decode_sound e
    rw [←ex,language_iff_sat]
    exact unsat

theorem complement_complete {x : Bits} (h : ¬LanguageOfCNF x) :
    ∃ w,verifyComplement x w=true := by
  cases e : decodeFormula x with
  | none => exact ⟨[],by simp [verifyComplement,e]⟩
  | some f =>
    have ex := decode_sound e
    rw [←ex,language_iff_sat] at h
    obtain ⟨w,ok⟩ := word_complete h
    exact ⟨w,by simp [verifyComplement,e,ok]⟩

theorem complement_certificate_iff (x : Bits) :
    (∃ w,verifyComplement x w=true) ↔ ¬LanguageOfCNF x :=
  ⟨fun ⟨_,h⟩ => complement_sound h,complement_complete⟩

def generateComplement (x : Bits) : Option Bits :=
  match decodeFormula x with
  | none => some []
  | some f => generateWord f

theorem generate_complement_sound {x w : Bits} (h : generateComplement x=some w) :
    verifyComplement x w=true := by
  cases e : decodeFormula x with
  | none => simp [verifyComplement,e]
  | some f =>
    have r : generateWord f=some w := by simpa [generateComplement,e] using h
    simp [verifyComplement,e,generate_word_sound r]

theorem generate_complement_complete {x : Bits} (h : ¬LanguageOfCNF x) :
    ∃ w,generateComplement x=some w := by
  cases e : decodeFormula x with
  | none => exact ⟨[],by simp [generateComplement,e]⟩
  | some f =>
    have ex := decode_sound e
    rw [←ex,language_iff_sat] at h
    obtain ⟨w,r,_⟩ := generate_word_complete h
    exact ⟨w,by simp [generateComplement,e,r]⟩

theorem generate_complement_iff (x : Bits) :
    (∃ w,generateComplement x=some w) ↔ ¬LanguageOfCNF x :=
  ⟨fun ⟨_,h⟩ => complement_sound (generate_complement_sound h),generate_complement_complete⟩

end ResolutionProof
end PvsNP.CNF
