import PvsNP.Printer.Tests

/-!
One traversal can print the original formula, the ordered dictionary of
literal indices, or a renamed formula. A format provides a clause terminator
and a verified local literal printer with read access to the dictionary.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer

def field (i : Nat) : Bits := unary i ++ [false]
def dictionary (ns : List Nat) : Bits := ns.flatMap field

variable {X : Type} {Γ : Context X}

def Available (Γ : Context X) (d : X → List Nat) :=
  Build Γ (fun x => dictionary (d x))

structure Format where
  finish : Bits
  put : List Nat → Literal → Bits
  cost : ∀ {Y : Type} {Δ : Context Y} {d : Y → List Nat} {i : Y → Nat} {a : Y → Bool},
    Available Δ d → Number Δ i → Flag Δ a →
      Build Δ (fun y => put (d y) ⟨i y,a y⟩)

def Format.line (e : Format) (ns : List Nat) (c : Clause) : Bits :=
  c.flatMap (e.put ns) ++ e.finish

def Format.print (e : Format) (ns : List Nat) (F : Formula) : Bits :=
  F.flatMap (e.line ns)

/-- Uniformly print the literals of a clause, without its terminator. -/
def Pieces (Γ : Context X) (c : X → Clause) : Prop :=
  ∀ (e : Format) (d : X → List Nat), Available Γ d →
    Build Γ (fun x => (c x).flatMap (e.put (d x)))

/-- Uniformly print all clauses in the given order, with terminators. -/
def Emits (Γ : Context X) (F : X → Formula) : Prop :=
  ∀ (e : Format) (d : X → List Nat), Available Γ d →
    Build Γ (fun x => e.print (d x) (F x))

theorem literal_cost {i : X → Nat} {b : X → Bool} (hi : Number Γ i) (hb : Flag Γ b) :
    Build Γ (fun x => litCode ⟨i x,b x⟩) :=
  ((((Build.const [true]).append hb.bit).append hi.word).append (Build.const [false])
    |>.append hi.word).append (Build.const [false])

def ordinary : Format where
  finish := [false]
  put _ := litCode
  cost _ hi hb := literal_cost hi hb

def collect : Format where
  finish := []
  put _ l := field l.index
  cost _ hi _ := hi.word.append (Build.const [false])

theorem collect_eq (F : Formula) : collect.print [] F = dictionary (names F) := by
  unfold Format.print Format.line
  simp only [collect,List.append_nil,dictionary,names,
    List.flatMap_map,List.flatten_eq_flatMap,List.flatMap_assoc,id]

namespace Pieces
variable {c u : X → Clause}

theorem nil : Pieces Γ (fun _ => []) := fun _ _ _ => Build.const []

theorem singleton {i : X → Nat} {a : X → Bool} (hi : Number Γ i) (ha : Flag Γ a) :
    Pieces Γ (fun x => [⟨i x,a x⟩]) := by
  intro e d hd
  exact (e.cost hd hi ha).congr fun _ => (List.flatMap_singleton _ _).symm

theorem append (hc : Pieces Γ c) (hu : Pieces Γ u) :
    Pieces Γ (fun x => c x ++ u x) := by
  intro e d hd
  exact ((hc e d hd).append (hu e d hd)).congr fun _ => List.flatMap_append.symm

theorem up (hc : Pieces Γ c) (n : X → Nat) :
    ∀ (e : Format) (d : X → List Nat), Available Γ d →
      Build (Γ.extend n) (fun y => (c y.1).flatMap (e.put (d y.1))) :=
  fun e d h => (hc e d h).up n

theorem line (hc : Pieces Γ c) : Emits Γ (fun x => [c x]) := by
  intro e d hd
  exact ((hc e d hd).append (Build.const e.finish)).congr
    fun _ => (List.flatMap_singleton _ _).symm

theorem mapped {n : X → Nat} (hn : Number Γ n) (f : (x : X) → Fin (n x) → Literal)
    (hi : Number (Γ.extend n) (fun y => (f y.1 y.2).index))
    (ha : Flag (Γ.extend n) (fun y => (f y.1 y.2).positive)) :
    Pieces Γ (fun x => (List.finRange (n x)).map (f x)) := by
  intro e d hd
  have h := Build.range hn (fun x j => e.put (d x) (f x j))
    (e.cost (Δ := Γ.extend n) (d := fun y => d y.1) (Build.up hd n) hi ha)
  exact h.congr fun x => (List.flatMap_map _ _ _).symm

end Pieces

namespace Emits
variable {F G : X → Formula}

theorem ordinary_code (h : Emits Γ F) : Build Γ (fun x => formulaCode (F x)) :=
  h ordinary (fun _ => []) (Build.const [])

theorem names_code (h : Emits Γ F) : Available Γ (fun x => names (F x)) :=
  (h collect (fun _ => []) (Build.const [])).congr fun x => collect_eq (F x)

theorem congr (h : Emits Γ F) (e : ∀ x, F x = G x) : Emits Γ G := by rwa [← funext e]

theorem append (hf : Emits Γ F) (hg : Emits Γ G) : Emits Γ (fun x => F x ++ G x) := by
  intro e d hd
  exact ((hf e d hd).append (hg e d hd)).congr fun _ => List.flatMap_append.symm

theorem unit {i : X → Nat} {a : X → Bool} (hi : Number Γ i) (ha : Flag Γ a) :
    Emits Γ (fun x => [[⟨i x,a x⟩]]) := (Pieces.singleton hi ha).line

theorem branch {P : X → Prop} [DecidablePred P] (h : Flag Γ (fun x => decide (P x)))
    (hf : Emits Γ F) (hg : Emits Γ G) : Emits Γ (fun x => if P x then F x else G x) := by
  intro e d hd
  exact (h.ite (hf e d hd) (hg e d hd)).congr fun x => by dsimp only; split <;> rfl

theorem range {n : X → Nat} (hn : Number Γ n) (f : (x : X) → Fin (n x) → Formula)
    (hf : Emits (Γ.extend n) (fun y => f y.1 y.2)) :
    Emits Γ (fun x => (List.finRange (n x)).flatMap (f x)) := by
  intro e d hd
  have h := Build.range hn (fun x j => e.print (d x) (f x j))
    (hf e (fun y => d y.1) (Build.up hd n))
  exact h.congr fun x => List.flatMap_assoc.symm

theorem mapped {n : X → Nat} (hn : Number Γ n) (f : (x : X) → Fin (n x) → Clause)
    (hf : Pieces (Γ.extend n) (fun y => f y.1 y.2)) :
    Emits Γ (fun x => (List.finRange (n x)).map (f x)) := by
  intro e d hd
  have h := Build.range hn (fun x j => e.line (d x) (f x j))
    ((hf e (fun y => d y.1) (Build.up hd n)).append (Build.const _))
  exact h.congr fun x => (List.flatMap_map _ _ _).symm

theorem fixed {A : Type} (as : List A) (f : X → A → Formula)
    (hf : ∀ a, Emits Γ (fun x => f x a)) : Emits Γ (fun x => as.flatMap (f x)) := by
  intro e d hd
  exact (Build.fixed as (fun x a => e.print (d x) (f x a))
    (fun a => hf a e d hd)).congr fun _ => List.flatMap_assoc.symm

end Emits
end PvsNP.Printing
