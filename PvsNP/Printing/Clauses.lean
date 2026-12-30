import PvsNP.Printing.Dense

/-!
Uniform traversal of one-hot constraints, repeated guards, implications
and frame copies. Both occurrences of a variable on the diagonal of the
pair enumeration are printed, as required by the original dictionary.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer
variable {X : Type} {Γ : Context X} {n : X → Nat}

theorem Pieces.branch {P : X → Prop} [DecidablePred P] {c u : X → Clause}
    (h : Flag Γ (fun x => decide (P x))) (hc : Pieces Γ c) (hu : Pieces Γ u) :
    Pieces Γ (fun x => if P x then c x else u x) := by
  intro e d hd
  exact (h.ite (hc e d hd) (hu e d hd)).congr fun x => by dsimp only; split <;> rfl

theorem pair_cost (ids : (x : X) → Fin (n x) → Nat) (i j : ∀ x, Fin (n x))
    (hi : Number Γ (fun x => (i x).val)) (hj : Number Γ (fun x => (j x).val))
    (ai : Number Γ (fun x => ids x (i x))) (aj : Number Γ (fun x => ids x (j x))) :
    Pieces Γ (fun x => Clauses.pair (ids x) (i x) (j x)) := by
  unfold Clauses.pair
  exact Pieces.branch (P := fun x => i x = j x) (Number.finEq hi hj)
    ((Pieces.singleton ai (Flag.const true)).append (Pieces.singleton ai (Flag.const false)))
    ((Pieces.singleton ai (Flag.const false)).append (Pieces.singleton aj (Flag.const false)))

/-- In the inner loop, the second index replaces the first one in the
    expression for the variable name. The original context is preserved. -/
theorem second_id (ids : (x : X) → Fin (n x) → Nat)
    (h : Number (Γ.extend n) (fun y => ids y.1 y.2)) :
    Number ((Γ.extend n).extend (fun y => n y.1)) (fun z => ids z.1.1 z.2) := by
  let π : Indices (fun y : Indices n => n y.1) → Indices n := fun z => ⟨z.1.1,z.2⟩
  let r : Option Γ.Var → Option (Option Γ.Var) := Option.map some
  exact h.word.changeVars (Δ := (Γ.extend n).extend (fun y => n y.1)) π r
    (fun _ => rfl) (by rintro (_ | _) _ <;> rfl)

theorem oneHot (hn : Number Γ n) (ids : (x : X) → Fin (n x) → Nat)
    (hi : Number (Γ.extend n) (fun y => ids y.1 y.2)) :
    Emits Γ (fun x => Clauses.oneHot (ids x)) := by
  unfold Clauses.oneHot
  refine Emits.append (Pieces.line (Pieces.mapped hn (fun x i => ⟨ids x i,true⟩)
    hi (Flag.const true))) ?_
  let n' := fun y : Indices n => n y.1
  refine Emits.range hn (fun x i => (List.finRange (n x)).map (Clauses.pair (ids x) i)) ?_
  refine Emits.mapped (hn.up n) (fun y j => Clauses.pair (ids y.1) y.2 j) ?_
  exact pair_cost (n := fun z : Indices n' => n z.1.1)
    (fun z => ids z.1.1) (fun z => z.1.2) (fun z => z.2)
    (hn.index.up n') (hn.up n).index (hi.up n') (second_id ids hi)

/-- A fixed number of guard literals, with data-dependent names and signs. -/
inductive Guard (Γ : Context X) : (X → Clause) → Prop where
  | nil : Guard Γ (fun _ => [])
  | cons {i : X → Nat} {a : X → Bool} {c : X → Clause} :
      Number Γ i → Flag Γ a → Guard Γ c → Guard Γ (fun x => ⟨i x,a x⟩::c x)

namespace Guard
variable {g : X → Clause} {i j : X → Nat} {a : X → Bool}

theorem pos (hi : Number Γ i) (hg : Guard Γ g) :
    Guard Γ (fun x => ⟨i x,true⟩ :: g x) := .cons hi (Flag.const _) hg

theorem up (h : Guard Γ g) (n : X → Nat) : Guard (Γ.extend n) (fun y => g y.1) := by
  induction h with
  | nil => exact .nil
  | cons hi ha _ ih => exact .cons (hi.up n) (ha.up n) ih

theorem negated (h : Guard Γ g) : Pieces Γ (fun x => (g x).map Clauses.neg) := by
  induction h with
  | nil => exact .nil
  | cons hi ha _ ih => exact (Pieces.singleton hi ha.not).append ih

theorem forbid (h : Guard Γ g) : Emits Γ (fun x => Clauses.forbid (g x)) := h.negated.line

theorem implies (h : Guard Γ g) (hi : Number Γ i) (ha : Flag Γ a) :
    Emits Γ (fun x => Clauses.implies (g x) ⟨i x,a x⟩) :=
  (h.negated.append (Pieces.singleton hi ha)).line

theorem snoc (h : Guard Γ g) (hi : Number Γ i) (ha : Flag Γ a) :
    Guard Γ (fun x => g x ++ [⟨i x,a x⟩]) := by
  induction h with
  | nil => exact .cons hi ha .nil
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ ih

theorem copy (h : Guard Γ g) (hi : Number Γ i) (hj : Number Γ j) :
    Emits Γ (fun x => Clauses.copy (g x) (i x) (j x)) :=
  ((h.snoc hi (Flag.const true)).implies hj (Flag.const true)).append
    ((h.snoc hi (Flag.const false)).implies hj (Flag.const false))

end Guard
end PvsNP.Printing
