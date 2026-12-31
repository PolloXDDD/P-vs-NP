import PvsNP.Printer.Iterate
import PvsNP.Printer.TwoCompile

/-! Indexed bit extraction, universal bounded checks, word
equality and two-input execution for compositional word builders. -/
set_option autoImplicit false
namespace PvsNP.Printer
open PolyBounds
variable {X : Type} {Γ : Context X}

theorem Build.bitAt {w : X → Bits} {i : X → Nat} (h : Build Γ w) (hi : Number Γ i) :
    Flag Γ (fun x => (w x)[i x]?.getD false) := by
  apply (h.atIndex hi (some true)).congr
  intro x
  cases e : (w x)[i x]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem Flag.allRange {n : X → Nat} (hn : Number Γ n)
    (f : (x : X) → Fin (n x) → Bool)
    (hf : Flag (Γ.extend n) (fun z => f z.1 z.2)) :
    Flag Γ (fun x => (List.finRange (n x)).all (f x)) := by
  have b := Build.range hn (fun x i => if f x i then [] else [true])
    (hf.select (Build.const []) (Build.const [true]))
  apply (b.test none).congr
  intro x
  let l := List.finRange (n x)
  change decide ((l.flatMap (fun i => if f x i then [] else [true])).head?=none)=l.all (f x)
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f x a <;> simp [e] at *; exact ih

theorem Flag.anyRange {n : X → Nat} (hn : Number Γ n)
    (f : (x : X) → Fin (n x) → Bool)
    (hf : Flag (Γ.extend n) (fun z => f z.1 z.2)) :
    Flag Γ (fun x => (List.finRange (n x)).any (f x)) := by
  apply ((Flag.allRange hn (fun x i => !f x i) hf.not).not).congr
  intro x
  let l := List.finRange (n x)
  change Bool.not (l.all (fun i => !f x i))=l.any (f x)
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f x a <;> simp [e,ih]

theorem Build.take {w : X → Bits} {n : X → Nat} (h : Build Γ w) (hn : Number Γ n) :
    Build Γ (fun x => (w x).take (n x)) := by
  let m := fun x => min ((w x).length) (n x)
  have hm : Number Γ m := h.length.min hn
  have ix := Number.index hm
  have bit := (h.up m).bitAt ix
  apply (Build.range hm (fun x i => [(w x)[i.val]?.getD false]) bit.bit).congr
  intro x
  have singleton_map {A B : Type} (l : List A) (f : A → B) :
      l.flatMap (fun i => [f i])=l.map f := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [singleton_map]
  apply List.ext_getElem
  · simp [List.length_take,m,Nat.min_comm]
  · intro i hi hj
    have e : i<m x := by simpa using hi
    have lt : i<(w x).length := Nat.lt_of_lt_of_le e (Nat.min_le_left _ _)
    simp [List.getElem?_eq_getElem lt]

theorem Flag.equalWords {a b : X → Bits} (ha : Build Γ a) (hb : Build Γ b) :
    Flag Γ (fun x => decide (a x=b x)) := by
  let n := fun x => (a x).length
  have hn : Number Γ n := ha.length
  have ix := Number.index hn
  have aa := (ha.up n).bitAt ix
  have bb := (hb.up n).bitAt ix
  have eq := (aa.and bb).or (aa.not.and bb.not)
  have eq' : Flag (Γ.extend n) (fun z =>
      ((a z.1)[z.2.val]?.getD false)==((b z.1)[z.2.val]?.getD false)) := by
    apply eq.congr
    intro z
    cases (a z.1)[z.2.val]?.getD false <;> cases (b z.1)[z.2.val]?.getD false <;> rfl
  have all := Flag.allRange hn (fun x (i : Fin (n x)) =>
    ((a x)[i.val]?.getD false)==((b x)[i.val]?.getD false)) eq'
  apply ((ha.length.eq hb.length).and all).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨len,h⟩
    apply List.ext_getElem len
    intro i hi hj
    have e := h (⟨i,hi⟩ : Fin (n x)) (by simp)
    simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using e
  · intro e
    rw [e]
    exact ⟨rfl,fun _ _ => rfl⟩

/-- Both real input words occupy fixed source registers. -/
def twoInput : Context (Bits × Bits) where
  Var := Bool
  get b p := if b then p.2 else p.1
  size p := p.1.length+p.2.length

theorem two_left : Build twoInput Prod.fst := by
  exact Build.var (Γ := twoInput) false identity (fun _ => Nat.le_add_right _ _)

theorem two_right : Build twoInput Prod.snd := by
  exact Build.var (Γ := twoInput) true identity (fun _ => Nat.le_add_left _ _)

theorem Flag.twoMachine {answer : Bits × Bits → Bool} (h : Flag twoInput answer) :
    ∃ (m : Machine) (p : Bound),∀ x w,
      m.eval x w (p.atSize (x.length+w.length))=some (answer (x,w)) := by
  obtain ⟨q,hq,_,H⟩ := h
  obtain ⟨p,hp⟩ := hq
  let loc : Bool → Nat := fun b => if b then 1 else 0
  obtain ⟨c,hc⟩ := H 2 loc (by intro b; cases b <;> decide)
  apply polyTwo c 2 p (fun x w => answer (x,w))
  intro x w
  have init : Inputs twoInput loc (x,w) (initialTwo x w) := by
    intro b
    cases b <;> simp [twoInput,loc,initialTwo, set]
  obtain ⟨t,r,_,out⟩ := hc (x,w) (initialTwo x w) init
  refine ⟨t,r.weaken (hp _),?_⟩
  rw [out]
  change ([answer (x,w)].head?==some true)=answer (x,w)
  cases e : answer (x,w) <;> rfl

end PvsNP.Printer
