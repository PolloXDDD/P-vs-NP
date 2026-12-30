import PvsNP.Printing.Slots

/-!
A finite coordinate shift is a boundary test and a total candidate index.
On failure the case emits a forbidden guard. The candidate is used only
on success. This retains the exact window semantics at both ends.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer RowCNF Window StepCNF
variable {X : Type} {Γ : Context X} {B : X → Nat}

def valid {r : Nat} (d : Move) (i : Coord r) : Bool :=
  match d with
  | .left => decide (0 < i.val)
  | .stay => true
  | .right => decide (i.val < 2*r)

def candidate {r : Nat} (d : Move) (i : Coord r) : Coord r :=
  match d with
  | .left => ⟨i.val-1,by omega⟩
  | .stay => i
  | .right => ⟨min (i.val+1) (2*r),by omega⟩

theorem motion {r : Nat} (d : Move) (i : Coord r) :
    shift d i = if valid d i then some (candidate d i) else none := by
  have h : valid d i = true ↔ Inside r (d.apply (pos i)) := by
    cases d <;> simp [valid,Inside,pos,Move.apply] <;> omega
  unfold shift
  by_cases ht : Inside r (d.apply (pos i))
  · rw [dite_eq_left ht,ite_eq_left (h.mpr ht)]
    congr 1
    apply pos_inj
    rw [pos_coord]
    cases d <;> simp only [Inside,pos,Move.apply,candidate] at ht ⊢ <;> omega
  · rw [dite_eq_right ht,ite_eq_right (mt h.mp ht)]

theorem valid_cost (d : Move) (h : Number Γ B) {i : ∀ x, Coord (B x)}
    (hi : Number Γ (fun x => (i x).val)) : Flag Γ (fun x => valid d (i x)) := by
  cases d with
  | left => exact (Number.const 0).lt hi
  | stay => exact Flag.const true
  | right => exact hi.lt (scale 2 h)

theorem candidate_cost (d : Move) (h : Number Γ B) {i : ∀ x, Coord (B x)}
    (hi : Number Γ (fun x => (i x).val)) :
    Number Γ (fun x => (candidate d (i x)).val) := by
  cases d with
  | left => exact hi.sub (Number.const 1)
  | stay => exact hi
  | right => exact hi.succ.min (scale 2 h)

theorem Emits.select {F G : X → Formula} {b : X → Bool} (h : Flag Γ b)
    (hf : Emits Γ F) (hg : Emits Γ G) :
    Emits Γ (fun x => if b x then F x else G x) := by
  intro e d hd
  exact (h.select (hf e d hd) (hg e d hd)).congr fun x => by dsimp only; split <;> rfl

end PvsNP.Printing
