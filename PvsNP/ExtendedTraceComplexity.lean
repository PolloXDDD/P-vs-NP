import PvsNP.ExtendedTraceMachine
import PvsNP.CookLevin

/-! Compose the *actual* Cook–Levin printer with the extended
trace verifier in the same two-input machine compiler.
This gives the conditional complexity-class implication without
postulating closure of NP under a black-box reduction. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open Printer PolyBounds ComputeCNF

theorem printed_verifier_builder (m : Machine) (p b : Bound) :
    Build twoInput (fun x => verifierCode m p b x.1) := by
  have len := two_left.length
  have hb := len.bound b
  have ht := (len.add hb).bound p
  exact (PvsNP.Printing.compile_cost m two_left hb ht).dense_code

theorem composed_verifier_machine (m : Machine) (p b : Bound) :
    ∃ (u : Machine) (q : Bound),∀ x w,
      u.eval x w (q.atSize (x.length+w.length))=
        some (verify (verifierCode m p b x) w) :=
  (extended_builder (printed_verifier_builder m p b) two_right).twoMachine

def ExtendedPolynomialBounded : Prop :=
  ∃ a : Bound,∀ f : Formula,¬Satisfiable f→∃ word : Bits,
    ExtendedResolution.verifyWord f word=true ∧ word.length≤a.atSize (formulaCode f).length

theorem verifier_complement_inNP {L : Language} {m : Machine} {p b : Bound}
    (v : Verifies m p b L) (short : ExtendedPolynomialBounded) :
    InNP (fun x => ¬L x) := by
  obtain ⟨a,A⟩ := short
  obtain ⟨d,D⟩ := verifierCode_size m p b
  obtain ⟨e,E⟩ := comp extended_trace_cap_poly (add identity (ofBound a))
  obtain ⟨size,S⟩ := comp (ofBound e) (ofBound d)
  obtain ⟨u,q,eval⟩ := composed_verifier_machine m p b
  refine ⟨size,u,q,fun x w => ⟨_,eval x w⟩,?_⟩
  intro x
  let F := dense (ComputeCNF.compile m x (b.atSize x.length)
    (p.atSize (x.length+b.atSize x.length)))
  have code : verifierCode m p b x=formulaCode F := rfl
  have sat : Satisfiable F ↔ L x := by
    have h := verifierCode_correct v x
    rwa [code,language_iff_sat] at h
  constructor
  · intro no
    have unsat : ¬Satisfiable F := fun h => no (sat.mp h)
    obtain ⟨source,ok,len⟩ := A F unsat
    obtain ⟨w,checked,wl⟩ := convert_extended_word ok
    have bnd : w.length≤e.atSize (formulaCode F).length :=
      Nat.le_trans wl (Nat.le_trans (extended_trace_cap_mono (Nat.add_le_add_left len _))
        (E (formulaCode F).length))
    have ds : (formulaCode F).length≤d.atSize x.length := by rw [←code]; exact D x
    have sz := Nat.le_trans bnd (Nat.le_trans (e.mono ds) (S x.length))
    refine ⟨w,sz,?_⟩
    rw [eval,code,checked]
  · rintro ⟨w,_,h⟩ yes
    have accepted : verify (formulaCode F) w=true := by
      rw [eval,code] at h
      exact Option.some.inj h
    exact sound_canonical accepted (sat.mpr yes)

/-- Conditional NP closure under complement, using a concrete
printer, a concrete total verifier and an actual polynomial
certificate-length hypothesis. -/
theorem np_closed_under_complement_of_extended_short (short : ExtendedPolynomialBounded)
    {L : Language} (h : InNP L) : InNP (complement L) := by
  obtain ⟨b,m,p,v⟩ := h
  exact verifier_complement_inNP v short

/-- Universally polynomial-size extended resolution implies
NP=coNP in this concrete machine model. Neither the short-proof
hypothesis nor P=NP is proved by this implication. -/
theorem np_eq_coNP_of_extended_short (short : ExtendedPolynomialBounded) :
    ∀ L : Language,InNP L ↔ InCoNP L := by
  intro L
  constructor
  · exact np_closed_under_complement_of_extended_short short
  · intro h
    have hc : InNP (complement (complement L)) :=
      np_closed_under_complement_of_extended_short short h
    have e : complement (complement L)=L := by
      funext x
      exact propext Classical.not_not
    exact e ▸ hc

end PvsNP.CNF.ExtendedResolution.Trace
