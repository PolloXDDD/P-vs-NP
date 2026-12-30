import PvsNP.Printing.Motion

/-!
A transition table lookup below depends only on the fixed state and
three alphabet symbols. Its three head positions range over the window.
Each branch follows the existing specification, including failure.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer RowCNF Window StepCNF
variable {X : Type} {Γ : Context X} {B old new xb wb : X → Nat}

theorem frozen (m : Machine) (b : Bool) (h : Number Γ B)
    (ho : Number Γ old) (hn : Number Γ new) (xb wb : X → Nat) :
    Emits Γ (fun x => caseFormula m (B:=B x) (old x) (new x) (xb x) (wb x) (.halted b)) := by
  have idx := ho.add (((Number.const m.q).add (scale 6 (window_size h))).add
    (Number.const (symbolIndex (some b)).val))
  exact all_slots h (Guard.pos idx .nil) ho hn (Updates.frozen (q:=m.q))

variable {i j k : ∀ x, Coord (B x)}

theorem running_guard {q : Nat} (s : Fin q) (a w d : Fin 3)
    (h : Number Γ B) (ho : Number Γ old) (hx : Number Γ xb) (hw : Number Γ wb)
    (hi : Number Γ (fun x => (i x).val)) (hj : Number Γ (fun x => (j x).val))
    (hk : Number Γ (fun x => (k x).val)) :
    Guard Γ (fun x => guard (B:=B x) (old x) (xb x) (wb x)
      (.running ⟨s,i x,j x,k x,a,w,d⟩)) := by
  have width := window_size h
  have qn := Number.const (Γ:=Γ) q
  have r := ho.add ((qn.add (scale 6 width)).add (Number.const (symbolIndex none).val))
  have st := ho.add (Number.const s.val)
  have input := ho.add (qn.add hi)
  have cert := ho.add ((qn.add width).add hj)
  have head := ho.add ((qn.add (scale 2 width)).add hk)
  have cellX := (hx.add (scale 3 hi)).add (Number.const a.val)
  have cellW := (hw.add (scale 3 hj)).add (Number.const w.val)
  have cellD := ho.add (((qn.add (scale 3 width)).add (scale 3 hk)).add (Number.const d.val))
  exact Guard.pos r (Guard.pos st (Guard.pos input (Guard.pos cert (Guard.pos head
    (Guard.pos cellX (Guard.pos cellW (Guard.pos cellD .nil)))))))

/-- A failed shift forbids the guard. Otherwise the update visits all
    slots and writes precisely the symbols specified by the transition. -/
theorem running (m : Machine) (s : Fin m.q) (a w d : Fin 3)
    (h : Number Γ B) (ho : Number Γ old) (hn : Number Γ new)
    (hx : Number Γ xb) (hw : Number Γ wb)
    (hi : Number Γ (fun x => (i x).val)) (hj : Number Γ (fun x => (j x).val))
    (hk : Number Γ (fun x => (k x).val)) :
    Emits Γ (fun x => caseFormula m (B:=B x) (old x) (new x) (xb x) (wb x)
      (.running ⟨s,i x,j x,k x,a,w,d⟩)) := by
  have hg := running_guard s a w d h ho hx hw hi hj hk
  cases act : m.transition s (symbolOf a) (symbolOf w) (symbolOf d) with
  | halt b =>
    apply (all_slots h hg ho hn (Updates.halt (q:=m.q) b)).congr
    intro x
    simp only [caseFormula,specification,act]
  | step st write di dj dk =>
    have updates := Updates.step st write h
      (candidate_cost di h hi) (candidate_cost dj h hj) (candidate_cost dk h hk) hk
    have good := all_slots h hg ho hn updates
    have bad := hg.forbid
    apply (Emits.select (valid_cost di h hi)
      (Emits.select (valid_cost dj h hj) (Emits.select (valid_cost dk h hk) good bad) bad) bad).congr
    intro x
    simp only [caseFormula,specification,act,motion]
    cases valid di (i x) <;> cases valid dj (j x) <;> cases valid dk (k x) <;> rfl

end PvsNP.Printing
