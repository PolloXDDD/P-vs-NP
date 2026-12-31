import PvsNP.AffineChargedWitness

/-! When the covering multiplicity is at most two, keep every pair
intersection as a negative charge. The signed cover is then exact,
so witness extraction needs only the same one-path affine cuts. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open DecisionDiagram.Branching.CoverTable.Signed (total indicator total_add total_congr)

def pairCharges (n : Nat) : Events → Events
  | [] => []
  | s::es => restrict n s es++pairCharges n es

theorem pair_charges_valid {n : Nat} {es : Events} (he : Valid n es) :
    Valid n (pairCharges n es) := by
  induction es with
  | nil => exact he
  | cons s es ih =>
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    intro q hq
    change q∈restrict n s es++pairCharges n es at hq
    rcases List.mem_append.mp hq with hm | hm
    · exact restrict_valid (he s (by simp)) ht q hm
    · exact ih ht q hm

theorem pair_charges_length (n : Nat) (es : Events) :
    (pairCharges n es).length≤pairChecks es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons s es ih =>
    change (restrict n s es++pairCharges n es).length≤es.length+pairChecks es.length
    rw [List.length_append]
    exact Nat.add_le_add (restrict_length n s es) ih

theorem multiplicity_append (es cs : Events) (a : Bits) :
    multiplicity (es++cs) a=multiplicity es a+multiplicity cs a := by
  simp [multiplicity,List.filter_append]

theorem pair_charge_exact {n : Nat} {es : Events} (he : Valid n es)
    (h : noTriples n es=true) :
    ∀ a : Bits,a.length=n →
      multiplicity (pairCharges n es) a+(if hit es a then 1 else 0)=multiplicity es a := by
  intro a len
  induction es with
  | nil => rfl
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    obtain ⟨dis,tail⟩ := Bool.and_eq_true_iff.mp h
    have q := ih ht tail
    change multiplicity (restrict n s es++pairCharges n es) a+
      (if systemTest s.basis a || hit es a then 1 else 0)=multiplicity (s::es) a
    rw [multiplicity_append,restrict_multiplicity hs ht len,multiplicity_cons]
    cases e : systemTest s.basis a
    · simpa [e] using q
    · have le := (disjoint_iff_multiplicity (restrict_valid hs ht)).mp dis a len
      rw [restrict_multiplicity hs ht len,e] at le
      simp only [ite_true] at le
      have hz := multiplicity_zero es a
      cases eh : hit es a
      · have z := hz.mpr eh
        simp [eh,z] at q ⊢
        omega
      · have nz : multiplicity es a≠0 := fun z => by
          have bad := hz.mp z
          rw [eh] at bad
          contradiction
        simp [eh] at q ⊢
        omega

theorem pair_charge_mass_exact {n : Nat} {es : Events} (he : Valid n es)
    (h : noTriples n es=true) : mass (pairCharges n es)+card n (hit es)=mass es := by
  have e : total n (fun a => Int.ofNat (multiplicity (pairCharges n es) a)+indicator (hit es a))=
      total n (fun a => Int.ofNat (multiplicity es a)) := by
    apply total_congr
    intro a len
    have eq := pair_charge_exact he h a len
    cases eh : hit es a <;> simp [indicator,eh] at eq ⊢ <;> omega
  rw [total_add,mass_total (pair_charges_valid he),mass_total he,total_filter_length] at e
  change Int.ofNat (mass (pairCharges n es))+Int.ofNat (card n (hit es))=Int.ofNat (mass es) at e
  apply Int.ofNat.inj
  change (↑(mass (pairCharges n es)+card n (hit es)) : Int)=↑(mass es)
  rw [Int.natCast_add]
  exact e

def pairCharged (n : Nat) (p : Problem) : Charged := ⟨p,pairCharges n p.2⟩

theorem pair_charged_valid {n : Nat} {p : Problem} (hp : p.Valid n)
    (h : noTriples n p.2=true) : (pairCharged n p).Valid n :=
  ⟨hp,pair_charges_valid hp.2,fun a len => Nat.le_of_eq (pair_charge_exact hp.2 h a len)⟩

theorem pair_charged_early {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) (h : noTriples n p.2=true) :
    chargeEarly (pairCharged n p)=true ↔ countForms n p.1.basis (clauses p.2)>0 := by
  have eq := pair_charge_mass_exact hp.2 h
  have eq' := allowed_card_exact hp hc
  rw [allowed_count hp]
  change Decidable.decide (mass p.2<2^p.1.key.free+mass (pairCharges n p.2))=true ↔ _
  rw [decide_eq_true_eq]
  omega

def pairWitness (n : Nat) (p : Problem) : Option Bits :=
  if noTriples n p.2 then chargedWitness n p.1.key.free (pairCharged n p) else none

theorem pair_witness_sound {n : Nat} {p : Problem} {a : Bits} (hp : p.Valid n)
    (e : pairWitness n p=some a) : a.length=n ∧ allowed p a=true := by
  unfold pairWitness at e
  split at e
  next yes => exact charged_witness_sound (pair_charged_valid hp yes) e
  next => contradiction

theorem pair_witness_complete {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) (h : noTriples n p.2=true)
    (pos : countForms n p.1.basis (clauses p.2)>0) : ∃ a,pairWitness n p=some a := by
  have positive := (pair_charged_early hp hc h).mpr pos
  obtain ⟨a,e⟩ := charged_witness_complete (pair_charged_valid hp h) positive (Nat.le_refl _)
  refine ⟨a,?_⟩
  simp only [pairWitness,h,ite_true]
  exact e

/-- One routine for the two certified cases. A failed result does not
claim UNSAT for an arbitrary residual. -/
def coverageWitness (n : Nat) (rs : System) (f : FormCNF) : Option Bits := do
  let p ← prepare n rs f
  if overlapEarly n p then treeWitness n p else pairWitness n p

theorem coverage_witness_sound {n : Nat} {rs : System} {f : FormCNF} {a : Bits}
    (hr : Bounded n rs) (hf : FormBounded n f)
    (e : coverageWitness n rs f=some a) :
    a.length=n ∧ systemTest rs a=true ∧ testForms f a=true := by
  unfold coverageWitness at e
  cases ep : prepare n rs f with
  | none => simp [ep] at e
  | some p =>
    have h := prepare_info hr hf
    have hp := h.1 p ep
    rw [ep] at e
    change (if overlapEarly n p then treeWitness n p else pairWitness n p)=some a at e
    have yes : a.length=n ∧ allowed p a=true := by
      split at e
      · exact tree_witness_sound hp e
      · exact pair_witness_sound hp e
    obtain ⟨len,ok⟩ := yes
    have ex := h.2.2 a len
    rw [ep] at ex
    change allowed p a=(systemTest rs a && testForms f a) at ex
    rw [ok] at ex
    exact ⟨len,Bool.and_eq_true_iff.mp ex.symm⟩

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

theorem pair_witness_cost_bound {n : Nat} {p : Problem} (hp : p.Valid n)
    (h : noTriples n p.2=true) :
    chargedCost n p.1.key.free (pairCharged n p)≤2*p.1.key.free*(p.2.length+pairChecks p.2.length+1) := by
  have b := charged_cost_bound (fuel:=p.1.key.free) (pair_charged_valid hp h)
  change chargedCost n p.1.key.free (pairCharged n p)≤2*p.1.key.free*(p.2.length+(pairCharges n p.2).length+1) at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (by have e := pair_charges_length n p.2; omega))

theorem coverage_witness_complete {n : Nat} {rs : System} {f : FormCNF} {p : Problem}
    (hr : Bounded n rs) (hf : FormBounded n f)
    (ep : prepare n rs f=some p) (positive : countForms n rs f>0)
    (h : overlapEarly n p=true ∨ noTriples n p.2=true) :
    ∃ a,coverageWitness n rs f=some a := by
  have hh := prepare_info hr hf
  have hp := hh.1 p ep
  have hc := (hh.2.1 p ep).1
  unfold coverageWitness
  rw [ep]
  by_cases e : overlapEarly n p=true
  · obtain ⟨a,ha⟩ := tree_witness_complete hp e
    exact ⟨a,by simp [e,ha]⟩
  · obtain ⟨a,ha⟩ := pair_witness_complete hp hc (h.resolve_left e)
      (by rwa [count_prepared hr hf ep])
    exact ⟨a,by simp [e,ha]⟩

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

/-- The four-event decision theorem also has a constructive form:
the witness routine succeeds on every satisfiable input of this size,
and its result is checked against the original affine-form formula. -/
theorem four_events_witness {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (small : f.length≤4)
    (positive : countForms n rs f>0) :
    ∃ a,coverageWitness n rs f=some a := by
  cases e : prepare n rs f with
  | none =>
    have z := count_no_base hr hf e
    omega
  | some p =>
    have hh := prepare_info hr hf
    have hp := hh.1 p e
    obtain ⟨hc,red⟩ := hh.2.1 p e
    have sz := Nat.le_trans (prepare_length hr hf e).1 small
    have yes := (reduced_four hp hc red sz).mpr (by rwa [count_prepared hr hf e])
    exact coverage_witness_complete hr hf e positive (Or.inl yes)

end PvsNP.CNF.Affine.Union
