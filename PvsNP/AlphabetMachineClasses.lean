import PvsNP.Simulation.AlphabetTracks

/-! The original P and NP are invariant under arbitrary fixed
finite numbers of work tapes and arbitrary fixed finite work
alphabets, with the same binary input/certificate convention.
No equality or separation of P and NP is asserted. -/
set_option autoImplicit false
namespace PvsNP
open Simulation (Listed)

def MultiAction.toAlphabet {q r : Nat} : MultiAction q r → AlphabetAction Symbol q r
  | .halt b => .halt b
  | .step s b i j d => .step s b i j d

def MultiMachine.toAlphabet {r : Nat} (m : MultiMachine r) : AlphabetMachine Symbol r :=
  ⟨m.q,m.start,none,fun s a w rs => (m.transition s a w rs).toAlphabet⟩

def MultiConfig.toAlphabet {q r : Nat} (c : MultiConfig q r) : AlphabetConfig Symbol q r :=
  ⟨c.state,c.input,c.cert,c.head,c.work⟩

theorem MultiConfig.to_alphabet_advance {q r : Nat} (c : MultiConfig q r) (s : Fin q)
    (b : Fin r → Symbol) (i j : Move) (d : Fin r → Move) :
    (c.advance s b i j d).toAlphabet=c.toAlphabet.advance s b i j d := rfl

theorem MultiMachine.to_alphabet_run {r : Nat} (m : MultiMachine r) (x w : Bits)
    (fuel : Nat) (c : MultiConfig m.q r) :
    m.toAlphabet.run x w fuel c.toAlphabet=m.run x w fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [AlphabetMachine.run,MultiMachine.run,toAlphabet]
    have hs : c.toAlphabet.state=c.state := rfl
    have hi : c.toAlphabet.input=c.input := rfl
    have hc : c.toAlphabet.cert=c.cert := rfl
    have hr : c.toAlphabet.read=c.read := rfl
    rw [hs,hi,hc,hr]
    cases m.transition c.state (load x c.input) (load w c.cert) c.read with
    | halt => rfl
    | step s b i j d =>
      change m.toAlphabet.run x w n (c.toAlphabet.advance s b i j d)=_
      rw [←MultiConfig.to_alphabet_advance]
      exact ih _

theorem MultiMachine.to_alphabet_eval {r : Nat} (m : MultiMachine r) (x w : Bits) (n : Nat) :
    m.toAlphabet.eval x w n=m.eval x w n :=
  m.to_alphabet_run x w n {state := m.start}

theorem alphabet_decides_to_original {A : Type} [Listed A] {r : Nat}
    {m : AlphabetMachine A r} {p : Bound} {L : Language} (h : AlphabetDecides m p L) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Decides t (simulationBound k p) L := by
  obtain ⟨t,k,hk,e⟩ := Simulation.AlphabetTracks.realize m
  refine ⟨t,k,hk,fun x => ?_⟩
  obtain ⟨b,yes,spec⟩ := h x
  refine ⟨b,?_,spec⟩
  exact t.run_mono x [] (simulation_bound k p x.length) _ b ((e x [] _).trans yes)

theorem alphabet_total_to_original {A : Type} [Listed A] {r : Nat}
    {m : AlphabetMachine A r} {p : Bound} (h : AlphabetTotal m p) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Total t (simulationBound k p) ∧
      ∀ x w : Bits,t.eval x w ((simulationBound k p).atSize (x.length+w.length))=
        m.eval x w (p.atSize (x.length+w.length)) := by
  obtain ⟨t,k,hk,e⟩ := Simulation.AlphabetTracks.realize m
  have same : ∀ x w : Bits,t.eval x w ((simulationBound k p).atSize (x.length+w.length))=
      m.eval x w (p.atSize (x.length+w.length)) := by
    intro x w
    obtain ⟨b,yes⟩ := h x w
    exact (t.run_mono x w (simulation_bound k p (x.length+w.length)) _ b ((e x w _).trans yes)).trans yes.symm
  refine ⟨t,k,hk,?_,same⟩
  intro x w
  obtain ⟨b,yes⟩ := h x w
  exact ⟨b,(same x w).trans yes⟩

theorem alphabet_verifies_to_original {A : Type} [Listed A] {r : Nat}
    {m : AlphabetMachine A r} {p size : Bound} {L : Language} (h : AlphabetVerifies m p size L) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Verifies t (simulationBound k p) size L := by
  obtain ⟨t,k,hk,total,same⟩ := alphabet_total_to_original h.1
  refine ⟨t,k,hk,total,fun x => ?_⟩
  rw [h.2 x]
  constructor <;> rintro ⟨w,hw,yes⟩ <;> refine ⟨w,hw,?_⟩
  · exact (same x w).trans yes
  · exact (same x w).symm.trans yes

theorem alphabet_inP_iff (L : Language) : AlphabetInP L ↔ InP L := by
  constructor
  · rintro ⟨A,r,m,p,listed,h⟩
    letI : Listed A := listed
    obtain ⟨t,k,_,ok⟩ := alphabet_decides_to_original h
    exact ⟨t,simulationBound k p,ok⟩
  · intro h
    obtain ⟨r,m,p,ok⟩ := inP_multi h
    refine ⟨Symbol,r,m.toAlphabet,p,inferInstance,fun x => ?_⟩
    simpa only [MultiMachine.to_alphabet_eval] using ok x

theorem alphabet_inNP_iff (L : Language) : AlphabetInNP L ↔ InNP L := by
  constructor
  · rintro ⟨A,r,m,p,size,listed,h⟩
    letI : Listed A := listed
    obtain ⟨t,k,_,ok⟩ := alphabet_verifies_to_original h
    exact ⟨size,t,simulationBound k p,ok⟩
  · intro h
    obtain ⟨r,m,p,size,ok⟩ := inNP_multi h
    refine ⟨Symbol,r,m.toAlphabet,p,size,inferInstance,?_,?_⟩
    · intro x w
      simpa only [MultiMachine.to_alphabet_eval] using ok.1 x w
    · intro x
      simpa only [MultiMachine.to_alphabet_eval] using ok.2 x

def AlphabetPEqualsNP : Prop := ∀ L,AlphabetInP L ↔ AlphabetInNP L

theorem alphabet_p_eq_np_iff : AlphabetPEqualsNP ↔ PEqualsNP := by
  constructor
  · intro h L
    rw [←alphabet_inP_iff L,←alphabet_inNP_iff L]
    exact h L
  · intro h L
    rw [alphabet_inP_iff L,alphabet_inNP_iff L]
    exact h L

end PvsNP
