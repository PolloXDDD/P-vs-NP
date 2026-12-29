import PvsNP.Machine

set_option autoImplicit false
namespace PvsNP

/-- Cotas de la forma c (n + 1)^k, que incluyen la cota cero. -/
structure Bound where
  c : Nat
  k : Nat

def Bound.atSize (p : Bound) (n : Nat) : Nat := p.c * (n + 1) ^ p.k

theorem Bound.mono (p : Bound) {n t : Nat} (h : n ≤ t) : p.atSize n ≤ p.atSize t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

def Decides (m : Machine) (p : Bound) (L : Language) : Prop :=
  ∀ x, ∃ b, m.eval x [] (p.atSize x.length) = some b ∧ (L x ↔ b = true)

def InP (L : Language) : Prop := ∃ m p, Decides m p L

/-- El verificador debe parar incluso con certificados demasiado largos. -/
def Total (m : Machine) (p : Bound) : Prop :=
  ∀ x w : Bits, ∃ b, m.eval x w (p.atSize (x.length + w.length)) = some b

def Verifies (m : Machine) (p size : Bound) (L : Language) : Prop :=
  Total m p ∧ ∀ x, L x ↔ ∃ w : Bits, w.length ≤ size.atSize x.length ∧
    m.eval x w (p.atSize (x.length + w.length)) = some true

def WithCertificates (size : Bound) (L : Language) : Prop :=
  ∃ m p, Verifies m p size L

def InNP (L : Language) : Prop := ∃ size, WithCertificates size L

/-- Pregunta abierta para las definiciones anteriores. -/
def PEqualsNP : Prop := ∀ L, InP L ↔ InNP L

theorem Decides.verifies {m : Machine} {p : Bound} {L : Language}
    (h : Decides m p L) (size : Bound) : Verifies m.blind p size L := by
  have same (x w : Bits) : ∃ b,
      m.blind.eval x w (p.atSize (x.length + w.length)) = some b ∧ (L x ↔ b = true) := by
    obtain ⟨b, r, ok⟩ := h x
    refine ⟨b, ?_, ok⟩
    rw [Machine.blind_eval]
    exact m.run_mono x [] (p.mono (Nat.le_add_right _ _)) _ b r
  constructor
  · intro x w
    obtain ⟨b, r, _⟩ := same x w
    exact ⟨b, r⟩
  intro x
  constructor
  · intro hx
    obtain ⟨b, r, ok⟩ := same x []
    exact ⟨[], Nat.zero_le _, (ok.mp hx) ▸ r⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨b, r, ok⟩ := same x w
    exact ok.mpr (Option.some.inj (r.symm.trans hw))

theorem p_subset_np {L : Language} (h : InP L) : InNP L := by
  obtain ⟨m, p, hm⟩ := h
  exact ⟨⟨0, 0⟩, m.blind, p, hm.verifies _⟩

/-- Si la longitud máxima es cero, el único certificado posible es []. -/
theorem empty_certificate_iff (L : Language) :
    WithCertificates ⟨0, 0⟩ L ↔ InP L := by
  constructor
  · rintro ⟨m, p, total, spec⟩
    refine ⟨m, p, fun x => ?_⟩
    obtain ⟨b, hb⟩ := total x []
    simp only [List.length_nil, Nat.add_zero] at hb
    refine ⟨b, hb, ?_⟩
    rw [spec]
    unfold Bound.atSize at hb
    simp [Bound.atSize, hb]
  · rintro ⟨m, p, h⟩
    exact ⟨m.blind, p, h.verifies _⟩

end PvsNP
