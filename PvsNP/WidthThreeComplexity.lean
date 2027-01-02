import PvsNP.WidthThreeBuild

/-! Conditional consequences of a short width-three proof system
through the actual Cook–Levin printer and the bounded static
width reduction. Both certificate and transition costs are
charged on their original bit inputs. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open Printer PolyBounds ComputeCNF

theorem composed_machine (m : Machine) (p b : Bound) :
    ∃ (u : Machine) (q : Bound),∀ x w,
      u.eval x w (q.atSize (x.length+w.length))=
        some (verify (verifierCode m p b x) w) :=
  (width_builder (ExtendedResolution.Trace.printed_verifier_builder m p b) two_right).twoMachine

theorem verifier_complement_inNP {L : Language} {m : Machine} {p b : Bound}
    (v : Verifies m p b L)
    (short : ExtendedPC.WidthThreePolynomialBounded ExtendedResolution.verifyWord) :
    InNP (fun x => ¬L x) := by
  obtain ⟨e,E⟩ := width_short_certificates short
  obtain ⟨d,D⟩ := verifierCode_size m p b
  obtain ⟨size,S⟩ := comp (ofBound e) (ofBound d)
  obtain ⟨u,q,eval⟩ := composed_machine m p b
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
    obtain ⟨w,checked,len⟩ := E F unsat
    have ds : (formulaCode F).length≤d.atSize x.length := by rw [←code]; exact D x
    have sz := Nat.le_trans len (Nat.le_trans (e.mono ds) (S x.length))
    refine ⟨w,sz,?_⟩
    rw [eval,code,checked]
  · rintro ⟨w,_,h⟩ yes
    have accepted : verify (formulaCode F) w=true := by
      rw [eval,code] at h
      exact Option.some.inj h
    exact sound_canonical accepted (sat.mpr yes)

theorem np_closed_under_complement_of_width_three_short
    (short : ExtendedPC.WidthThreePolynomialBounded ExtendedResolution.verifyWord)
    {L : Language} (h : InNP L) : InNP (complement L) := by
  obtain ⟨b,m,p,v⟩ := h
  exact verifier_complement_inNP v short

theorem np_eq_coNP_of_width_three_extended_short
    (short : ExtendedPC.WidthThreePolynomialBounded ExtendedResolution.verifyWord) :
    ∀ L : Language,InNP L ↔ InCoNP L := by
  intro L
  constructor
  · exact np_closed_under_complement_of_width_three_short short
  · intro h
    have hc : InNP (complement (complement L)) :=
      np_closed_under_complement_of_width_three_short short h
    have e : complement (complement L)=L := by
      funext x
      exact propext Classical.not_not
    exact e ▸ hc

/-- The actual degree-three extension-calculus word hypothesis
transfers by the proved encoded proof-size equivalence. -/
theorem np_eq_coNP_of_width_three_degree_three_short
    (short : ExtendedPC.WidthThreePolynomialBounded ExtendedPC.verifyWord) :
    ∀ L : Language,InNP L ↔ InCoNP L :=
  np_eq_coNP_of_width_three_extended_short (ExtendedPC.width_three_polynomial_bounded_iff.mpr short)

end PvsNP.CNF.WidthThree
