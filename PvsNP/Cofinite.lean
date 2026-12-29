import PvsNP.Splice

/-! Las clases de tiempo son invariantes bajo un número finito de cambios.
    La construcción conserva el grado de la cota y, en NP, el tamaño de
    certificado. -/
set_option autoImplicit false
namespace PvsNP

def raiseTime (p : Bound) (n : Nat) : Bound := ⟨2*n + 2 + p.c, p.k⟩

theorem raiseTime_le (p : Bound) (n l : Nat) :
    2*n+2 + p.atSize l ≤ (raiseTime p n).atSize l := by
  simp only [Bound.atSize, raiseTime]
  rw [Nat.add_mul (2*n+2) p.c]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))) _

theorem Splice.longer (m : Machine) (n : Nat) (f : Bits → Bool) (x w : Bits)
    (p : Bound) (l : Nat) (b : Bool)
    (res : (if x.length ≤ n then some (f x) else m.eval x w (p.atSize l)) = some b) :
    (Splice.patch m n f).eval x w ((raiseTime p n).atSize l) = some b := by
  exact (Splice.patch m n f).run_mono x w (raiseTime_le p n l) _ _
    ((Splice.eval m n f x w _).trans res)

def TailDecides (m : Machine) (p : Bound) (L : Language) (n : Nat) : Prop :=
  ∀ x : Bits, n < x.length → CorrectAt m p L x

theorem TailDecides.inP {m : Machine} {p : Bound} {L : Language} {n : Nat}
    (ok : TailDecides m p L n) : InP L := by
  classical
  let f := fun x => decide (L x)
  refine ⟨Splice.patch m n f, raiseTime p n, fun x => ?_⟩
  by_cases h : x.length ≤ n
  · exact ⟨f x, Splice.longer _ _ _ _ _ _ _ _ (by rw [ite_eq_left h]), by simp [f]⟩
  · obtain ⟨b, hb, yes⟩ := ok x (Nat.lt_of_not_ge h)
    exact ⟨b, Splice.longer _ _ _ _ _ _ _ _ (by rw [ite_eq_right h]; exact hb), yes⟩

def SameTail (L K : Language) : Prop :=
  ∃ n : Nat, ∀ x : Bits, n < x.length → (L x ↔ K x)

theorem SameTail.symm {L K : Language} (h : SameTail L K) : SameTail K L := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun x hx => (hn x hx).symm⟩

theorem SameTail.transfer_p {L K : Language} (h : SameTail L K) (hp : InP L) : InP K := by
  obtain ⟨n, same⟩ := h
  obtain ⟨m, p, ok⟩ := hp
  apply TailDecides.inP (m := m) (p := p) (n := n)
  intro x hx
  obtain ⟨b, hb, yes⟩ := ok x
  exact ⟨b, hb, (same x hx).symm.trans yes⟩

theorem SameTail.inP_iff {L K : Language} (h : SameTail L K) : InP L ↔ InP K :=
  ⟨h.transfer_p, h.symm.transfer_p⟩

theorem SameTail.transfer_certificates {L K : Language} (h : SameTail L K)
    {size : Bound} (hv : WithCertificates size L) : WithCertificates size K := by
  classical
  obtain ⟨n, same⟩ := h
  obtain ⟨m,p,total,ok⟩ := hv
  let f := fun x => decide (K x)
  let machine := Splice.patch m n f
  have short (x w : Bits) (hx : x.length ≤ n) :
      machine.eval x w ((raiseTime p n).atSize (x.length + w.length)) = some (f x) :=
    Splice.longer m n f x w p _ _ (by rw [ite_eq_left hx])
  have long (x w : Bits) (hx : ¬ x.length ≤ n) :
      machine.eval x w ((raiseTime p n).atSize (x.length + w.length)) =
      m.eval x w (p.atSize (x.length + w.length)) := by
    obtain ⟨b, hb⟩ := total x w
    rw [hb]
    exact Splice.longer m n f x w p _ _ (by rw [ite_eq_right hx, hb])
  refine ⟨machine, raiseTime p n, ?_, fun x => ?_⟩
  · intro x w
    by_cases hx : x.length ≤ n
    · exact ⟨_, short x w hx⟩
    · rw [long x w hx]; exact total x w
  · by_cases hx : x.length ≤ n
    · constructor
      · intro yes
        exact ⟨[], Nat.zero_le _, by rw [short x [] hx]; simp [f, yes]⟩
      · rintro ⟨w, _, yes⟩
        rw [short x w hx] at yes
        simpa [f] using yes
    · rw [← same x (Nat.lt_of_not_ge hx), ok]
      simp only [long x _ hx]

theorem SameTail.inNP_iff {L K : Language} (h : SameTail L K) : InNP L ↔ InNP K := by
  constructor
  · rintro ⟨size, hv⟩; exact ⟨size, h.transfer_certificates hv⟩
  · rintro ⟨size, hv⟩; exact ⟨size, h.symm.transfer_certificates hv⟩

/-- Cualquier candidato que falle solo en entradas acotadas se puede reparar. -/
theorem outside_iff_arbitrarily_long (L : Language) :
    ¬ InP L ↔ ∀ (m : Machine) (p : Bound) (n : Nat),
      ∃ x : Bits, n < x.length ∧ ¬ CorrectAt m p L x := by
  constructor
  · intro no m p n
    apply Classical.byContradiction
    intro h
    apply no
    exact TailDecides.inP (m := m) (p := p) (n := n) fun x hx =>
      Classical.byContradiction fun bad => h ⟨x, hx, bad⟩
  · rintro fail ⟨m, p, ok⟩
    obtain ⟨x, _, bad⟩ := fail m p 0
    exact bad (ok x)

end PvsNP
