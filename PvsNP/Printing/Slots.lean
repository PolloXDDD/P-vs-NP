import PvsNP.Printing.Rows

/-!
The state and alphabet ranges are fixed once the verifier is fixed.
Only tape coordinates require a data-dependent loop within a row.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer RowCNF Window StepCNF
variable {X : Type} {Γ : Context X} {B old new : X → Nat} {q : Nat}

def effect (g : Clause) (i j : Nat) : Update → Formula
  | .copy => Clauses.copy g i j
  | .value b => Clauses.implies g ⟨j,b⟩

def PrintableUpdate (Γ : Context X) (u : X → Update) : Prop :=
  ∀ {g : X → Clause} {i j : X → Nat}, Guard Γ g → Number Γ i → Number Γ j →
    Emits Γ (fun x => effect (g x) (i x) (j x) (u x))

namespace PrintableUpdate
theorem copy : PrintableUpdate Γ (fun _ => .copy) := fun h hi hj => h.copy hi hj
theorem value {a : X → Bool} (ha : Flag Γ a) :
    PrintableUpdate Γ (fun x => .value (a x)) := fun h _ hj => h.implies hj ha
theorem const (a : Bool) : PrintableUpdate Γ (fun _ => .value a) := value (Flag.const _)

theorem branch {P : X → Prop} [DecidablePred P] {u v : X → Update}
    (h : Flag Γ (fun x => decide (P x))) (hu : PrintableUpdate Γ u) (hv : PrintableUpdate Γ v) :
    PrintableUpdate Γ (fun x => if P x then u x else v x) := by
  intro g i j hg hi hj
  exact (Emits.branch h (hu hg hi hj) (hv hg hi hj)).congr fun x => by
    dsimp only
    split <;> rfl

end PrintableUpdate

abbrev CellsOf (B : X → Nat) := Indices (fun x => W (B x))
abbrev cells (Γ : Context X) (B : X → Nat) := Γ.extend (fun x => W (B x))

structure Updates (Γ : Context X) (q : Nat) (B : X → Nat)
    (f : (x : X) → Slot q (B x) → Update) : Prop where
  state : ∀ i, PrintableUpdate Γ (fun x => f x (.state i))
  input : PrintableUpdate (cells Γ B) (fun y => f y.1 (.input y.2))
  cert : PrintableUpdate (cells Γ B) (fun y => f y.1 (.cert y.2))
  head : PrintableUpdate (cells Γ B) (fun y => f y.1 (.head y.2))
  work : ∀ s, PrintableUpdate (cells Γ B) (fun y => f y.1 (.work y.2 s))
  result : ∀ s, PrintableUpdate Γ (fun x => f x (.result s))

variable {g : X → Clause} {f : (x : X) → Slot q (B x) → Update}

theorem effect_slot {z : (x : X) → Slot q (B x)}
    (hg : Guard Γ g) (ho : Number Γ old) (hn : Number Γ new)
    (hz : Number Γ (fun x => offset (z x))) (u : PrintableUpdate Γ (fun x => f x (z x))) :
    Emits Γ (fun x => slotFormula (g x) (old x) (new x) (f x) (z x)) := by
  apply (u hg (ho.add hz) (hn.add hz)).congr
  intro x
  simp only [slotFormula]
  cases f x (z x) <;> rfl

theorem all_slots (h : Number Γ B) (hg : Guard Γ g)
    (ho : Number Γ old) (hn : Number Γ new) (u : Updates Γ q B f) :
    Emits Γ (fun x => (slots q (B x)).flatMap (slotFormula (g x) (old x) (new x) (f x))) := by
  let w := fun x => W (B x)
  have hw := window_size h
  have qi := Number.const (Γ:=Γ) q
  let print := fun x => slotFormula (g x) (old x) (new x) (f x)
  have st := Emits.fixed (List.finRange q) (fun x i => print x (.state i)) (fun i =>
    effect_slot (f:=f) (z:=fun _ => .state i) hg ho hn (Number.const i.val) (u.state i))
  let F := fun y : CellsOf B => f y.1
  have inp := Emits.range hw (fun x i => print x (.input i))
    (effect_slot (f:=F) (z:=fun y => .input y.2) (hg.up w) (ho.up w) (hn.up w)
      ((qi.up w).add hw.index) u.input)
  have cert := Emits.range hw (fun x i => print x (.cert i))
    (effect_slot (f:=F) (z:=fun y => .cert y.2) (hg.up w) (ho.up w) (hn.up w)
      (((qi.add hw).up w).add hw.index) u.cert)
  have head := Emits.range hw (fun x i => print x (.head i))
    (effect_slot (f:=F) (z:=fun y => .head y.2) (hg.up w) (ho.up w) (hn.up w)
      (((qi.add (scale 2 hw)).up w).add hw.index) u.head)
  have work := Emits.range hw (fun x i => (List.finRange 3).flatMap (fun s => print x (.work i s)))
    (Emits.fixed (List.finRange 3) (fun (y : CellsOf B) s => print y.1 (.work y.2 s)) (fun s =>
      effect_slot (f:=F) (z:=fun y => .work y.2 s) (hg.up w) (ho.up w) (hn.up w)
        ((((qi.add (scale 3 hw)).up w).add (scale 3 hw.index)).add (Number.const s.val)) (u.work s)))
  have res := Emits.fixed (List.finRange 3) (fun x s => print x (.result s)) (fun s =>
    effect_slot (f:=f) (z:=fun _ => .result s) hg ho hn
      ((qi.add (scale 6 hw)).add (Number.const s.val)) (u.result s))
  apply (((((st.append inp).append cert).append head).append work).append res).congr
  intro x
  simp only [slots,List.flatMap_append,List.flatMap_assoc,List.flatMap_map,print]

open PrintableUpdate

theorem Updates.frozen : Updates Γ q B (fun _ _ => .copy) :=
  ⟨fun _ => copy,copy,copy,copy,fun _ => copy,fun _ => copy⟩

theorem Updates.halt (b : Bool) : Updates Γ q B (fun _ => haltUpdate b) :=
  ⟨fun _ => copy,copy,copy,copy,fun _ => copy,fun s => const (decide (s=symbolIndex (some b)))⟩

theorem compares (h : Number Γ B) {i : (x : X) → Coord (B x)}
    (hi : Number Γ (fun x => (i x).val)) :
    Flag (cells Γ B) (fun y => decide (y.2 = i y.1)) :=
  Number.finEq (n := fun y : CellsOf B => W (B y.1)) (i:=fun y => y.2) (j:=fun y => i y.1)
    (window_size h).index (hi.up _)

theorem Updates.step (s : Fin q) (b : Symbol) (h : Number Γ B)
    {i j k z : (x : X) → Coord (B x)}
    (hi : Number Γ (fun x => (i x).val)) (hj : Number Γ (fun x => (j x).val))
    (hk : Number Γ (fun x => (k x).val)) (hz : Number Γ (fun x => (z x).val)) :
    Updates Γ q B (fun x => stepUpdate s (i x) (j x) (k x) (z x) b) := by
  refine ⟨fun a => const (decide (a=s)),value (compares h hi),value (compares h hj),
    value (compares h hk),?_,fun a => const (decide (a=symbolIndex none))⟩
  intro a
  exact PrintableUpdate.branch (P:=fun y : CellsOf B => y.2 = z y.1) (compares h hz)
    (const (decide (a=symbolIndex b))) copy

theorem middle (B : Nat) (h : Inside B 0) : (coord B 0 h).val = B := by simp [coord]

theorem Updates.initial (m : Machine) (h : Number Γ B) :
    Updates Γ m.q B (fun x z => .value (bitAt ⟨Window.initial m (B x),none⟩ z)) := by
  have eq (x : X) : (Window.initial m (B x)).input.val = B x := middle _ (by unfold Inside; omega)
  have c := compares h (i := fun x => (Window.initial m (B x)).input) (h.congr (fun x => (eq x).symm))
  exact ⟨fun a => const (decide (a=m.start)),value c,value c,value c,
    fun a => const (decide (a=symbolIndex none)),fun a => const (decide (a=symbolIndex none))⟩

theorem fixed_snapshot (m : Machine) (h : Number Γ B) (hb : Number Γ old) :
    Emits Γ (fun x => TraceCNF.fixedSnapshot (old x) ⟨Window.initial m (B x),none⟩) := by
  apply (all_slots h Guard.nil hb hb (Updates.initial m h)).congr
  intro x
  unfold TraceCNF.fixedSnapshot
  induction slots m.q (B x) <;> simp [slotFormula,Clauses.implies, *]

end PvsNP.Printing
