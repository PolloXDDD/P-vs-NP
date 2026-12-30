import PvsNP.CNFParse
import PvsNP.SynthesisSamples

/-! A smaller, executable certificate search for the exact canonical CNF
language. Unary-return variable indices bound the relevant assignment
length by at most half the bit length, minus the delimiter overhead. This saves exponential enumeration work,
but does not turn the search into a polynomial-time SAT algorithm. -/
set_option autoImplicit false
namespace PvsNP.CNF
open SynthesisSamples

theorem literal_twice_le_clause {l : Literal} {c : Clause} (h : l ∈ c) :
    2*l.index+5 ≤ (clauseCode c).length := by
  induction c with
  | nil => simp at h
  | cons a c ih =>
    simp only [List.mem_cons] at h
    simp only [clauseCode,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
      literal_length] at *
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem literal_twice_le_formula {l : Literal} {c : Clause} {f : Formula}
    (hc : c ∈ f) (hl : l ∈ c) : 2*l.index+5 ≤ (formulaCode f).length := by
  induction f with
  | nil => simp at hc
  | cons a f ih =>
    simp only [List.mem_cons] at hc
    simp only [formulaCode,List.flatMap_cons,List.length_append] at *
    rcases hc with rfl | hc
    · have := literal_twice_le_clause hl; omega
    · have := ih hc; omega

theorem check_complete_half {f : Formula} (h : Satisfiable f) :
    ∃ w : Bits, w.length = ((formulaCode f).length-3)/2 ∧ check w f = true := by
  obtain ⟨a,ha⟩ := h
  let n := ((formulaCode f).length-3)/2
  let w : Bits := List.ofFn (fun i : Fin n => a i.val)
  have len : w.length = n := by simp [w]
  have lt (c : Clause) (hc : c ∈ f) (l : Literal) (hl : l ∈ c) : l.index < w.length := by
    have h := literal_twice_le_formula hc hl
    rw [len]
    dsimp [n]
    omega
  refine ⟨w,len,?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  apply (clauseOK_spec w false c).mpr
  refine ⟨fun l hl => lt c hc l hl,Or.inr ?_⟩
  obtain ⟨l,hl,yes⟩ := ha c hc
  refine ⟨l,hl,?_⟩
  rw [List.getElem?_eq_getElem (lt c hc l hl)]
  simp [w,yes]

def fastLabel (x : Bits) : Bool :=
  (Prefix.words ((x.length-3)/2)).any fun w => scan w (.boundary .fresh) 0 x

theorem fastLabel_correct (x : Bits) : fastLabel x=true ↔ LanguageOfCNF x := by
  constructor
  · intro h
    obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp h
    have len := (Prefix.mem_words _ _).mp hw
    exact ⟨w,by rw [linear_at]; omega,yes⟩
  · intro h
    obtain ⟨f,rfl,sat⟩ := (language_exact x).mp h
    obtain ⟨w,len,yes⟩ := check_complete_half sat
    exact List.any_eq_true.mpr ⟨w,(Prefix.mem_words _ _).mpr (by omega),by rw [scan_formula]; exact yes⟩

theorem fastLabel_eq (r : Nat) (x : Bits) : fastLabel x = (labelled r x).label := by
  apply Bool.eq_iff_iff.mpr
  exact (fastLabel_correct x).trans (labelled_correct r x)

def fastSamples (r horizon : Nat) : List Sample :=
  ((Prefix.words horizon).filter (fun x => decide (r<x.length))).map
    fun x => ⟨x,fastLabel x,(budget r).atSize x.length⟩

theorem fastSamples_eq (r horizon : Nat) : fastSamples r horizon = allSamples r horizon := by
  unfold fastSamples allSamples
  apply List.map_congr_left
  intro x _
  simp [labelled,fastLabel_eq r x]

end PvsNP.CNF
