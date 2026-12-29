import PvsNP.Classes

set_option autoImplicit false
namespace PvsNP.Examples

/-- El verificador acepta exactamente cuando el primer bit del certificado es 1. -/
def first : Machine where
  q := 1
  start := 0
  transition := fun _ _ w _ => .halt (w.getD false)

def one : Bound := ⟨1, 0⟩
def allStrings : Language := fun _ => True

theorem first_eval (x w : Bits) :
    first.eval x w 1 = some (w.head?.getD false) := by
  cases w <;> rfl

theorem first_verifies : Verifies first one one allStrings := by
  constructor
  · intro x w
    exact ⟨_, first_eval x w⟩
  · intro x
    exact ⟨fun _ => ⟨[true], Nat.le_refl 1, rfl⟩, fun _ => trivial⟩

theorem empty_fails : ¬ Decides first one allStrings := by
  intro h
  obtain ⟨b, r, ok⟩ := h []
  have hb : b = true := ok.mp trivial
  rw [hb] at r
  exact Bool.false_ne_true (Option.some.inj (show some false = some true from r))

/-- El fallo anterior solo concierne a una máquina. Otra decide el lenguaje. -/
theorem allStrings_in_p : InP allStrings := by
  let accept : Machine := ⟨1, 0, fun _ _ _ _ => .halt true⟩
  exact ⟨accept, one, fun _ => ⟨true, rfl, by simp [allStrings]⟩⟩

/-- Simulación de lectura, escritura y desplazamiento. -/
def copy : Machine where
  q := 3
  start := 0
  transition := fun s x _ work =>
    if s = 0 then .step 1 x .right .stay .right
    else if s = 1 then .step 2 none .stay .stay .left
    else .halt (work.getD false)

example : copy.eval [true, false] [] 2 = none := by decide
example : copy.eval [true, false] [] 3 = some true := by decide
example : copy.eval [false, true] [] 3 = some false := by decide
example : copy.eval [] [] 3 = some false := by decide
example : first.blind.eval [] [true] 1 = some false := by decide

end PvsNP.Examples
