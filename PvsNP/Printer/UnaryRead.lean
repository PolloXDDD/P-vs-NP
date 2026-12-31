import PvsNP.Printer.WordAccess
import PvsNP.CNFDecode

/-! Total unary-delimiter reading in the verified word language.
The implementation uses bounded positional checks, not an oracle
for the length of an arbitrary unary prefix. -/
set_option autoImplicit false
namespace PvsNP.Printer
open PolyBounds
variable {X : Type} {Γ : Context X}

def leadingOnes : Bits → Nat
  | true::xs => leadingOnes xs+1
  | _ => 0

theorem leading_le_length (w : Bits) : leadingOnes w≤w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b xs ih => cases b <;> simp [leadingOnes] <;> omega

theorem prefix_true_iff (w : Bits) (k : Nat) :
    (∀ i<k,w[i]?.getD false=true) ↔ k≤leadingOnes w := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => simp [leadingOnes]
    | succ k =>
      constructor
      · intro h
        have e := h 0 (by omega)
        contradiction
      · simp [leadingOnes]
  | cons b xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases b with
      | false =>
        constructor
        · intro h
          have e := h 0 (by omega)
          contradiction
        · simp [leadingOnes]
      | true =>
        simp only [leadingOnes,Nat.add_le_add_iff_right]
        rw [←ih]
        constructor
        · intro h i hi
          exact h (i+1) (by omega)
        · intro h i hi
          cases i with
          | zero => rfl
          | succ i => exact h i (by omega)

theorem prefix_all_iff (w : Bits) (k : Nat) :
    (List.finRange k).all (fun i => w[i.val]?.getD false)=decide (k≤leadingOnes w) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,←prefix_true_iff,List.all_eq_true]
  constructor
  · intro h i hi
    exact h ⟨i,hi⟩ (by simp)
  · intro h i _
    exact h i.val i.isLt

theorem range_ones (n k : Nat) :
    (List.range n).flatMap (fun i => if i<k then [true] else [])=unary (min n k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]
    by_cases h : n<k
    · have a : min n k=n := Nat.min_eq_left (by omega)
      have b : min (n+1) k=n+1 := Nat.min_eq_left (by omega)
      rw [a,b,ite_eq_left h]
      change List.replicate n true++List.replicate 1 true=List.replicate (n+1) true
      exact List.replicate_append_replicate
    · have a : min n k=k := Nat.min_eq_right (by omega)
      have b : min (n+1) k=k := Nat.min_eq_right (by omega)
      simp [a,b,h]

theorem leading_builder {w : X → Bits} (hw : Build Γ w) :
    Number Γ (fun x => leadingOnes (w x)) := by
  let n := fun x => (w x).length
  have hn : Number Γ n := hw.length
  have hi := Number.index hn
  let m := fun z : Indices n => z.2.val+1
  have hm : Number (Γ.extend n) m := hi.succ
  have inner := ((hw.up n).up m).bitAt (Number.index hm)
  have all := Flag.allRange hm
    (fun z (i : Fin (m z)) => (w z.1)[i.val]?.getD false) inner
  have test : Flag (Γ.extend n) (fun z => decide (z.2.val<leadingOnes (w z.1))) := by
    apply all.congr
    intro z
    rw [prefix_all_iff]
    rfl
  have bt : Build (Γ.extend n) (fun z => if z.2.val<leadingOnes (w z.1) then [true] else []) :=
    (test.select (Build.const [true]) (Build.const [])).congr (fun _ => by simp)
  have b := Build.range hn (fun x (i : Fin (n x)) => if i.val<leadingOnes (w x) then [true] else []) bt
  apply b.congr
  intro x
  change (List.finRange (n x)).flatMap (fun i => if i.val<leadingOnes (w x) then [true] else [])=_
  have eq : List.range (n x)=(List.finRange (n x)).map Fin.val := by
    apply List.ext_getElem <;> simp
  calc
    _ = ((List.finRange (n x)).map Fin.val).flatMap (fun i => if i<leadingOnes (w x) then [true] else []) := by simp [List.flatMap_map]
    _ = _ := by rw [←eq,range_ones,Nat.min_eq_right (leading_le_length _)]

theorem unary_delimiter {w : X → Bits} (hw : Build Γ w) :
    Flag Γ (fun x => decide ((w x)[leadingOnes (w x)]?=some false)) :=
  hw.atIndex (leading_builder hw) (some false)

theorem unary_rest {w : X → Bits} (hw : Build Γ w) :
    Build Γ (fun x => (w x).drop (leadingOnes (w x)+1)) :=
  (hw.drop (leading_builder hw).succ.word).congr (fun _ => by simp)

theorem read_unary_exact (w : Bits) :
    CNF.Decode.readUnary w=
      if w[leadingOnes w]?=some false then some (leadingOnes w,w.drop (leadingOnes w+1)) else none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [CNF.Decode.readUnary,leadingOnes,List.getElem?_cons_succ,List.drop_succ_cons,ih]
      split <;> rfl

end PvsNP.Printer
