import PvsNP.Printing.Clauses

/-!
Traverse the input and certificate tapes and the one-hot constraints of
a snapshot row. Signed tape positions are implemented by a nonnegative
comparison followed by truncated subtraction.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer Window RowCNF TapeCNF
variable {X : Type} {Γ : Context X} {B base start t : X → Nat}

theorem scale (k : Nat) (h : Number Γ B) : Number Γ (fun x => k * B x) :=
  (Number.const k).mul h

theorem window_size (h : Number Γ B) : Number Γ (fun x => W (B x)) := (scale 2 h).succ

theorem row_width (q : Nat) (h : Number Γ B) : Number Γ (fun x => width q (B x)) :=
  ((Number.const q).add (scale 6 (window_size h))).add (Number.const 3)

theorem row_base (q : Nat) (h : Number Γ B) (hs : Number Γ start) (ht : Number Γ t) :
    Number Γ (fun x => rowBase q (B x) (start x) (t x)) :=
  hs.add (ht.mul (row_width q h))

theorem row_cost (q : Nat) (h : Number Γ B) (hb : Number Γ base) :
    Emits Γ (fun x => rowFormula q (B x) (base x)) := by
  let w := fun x => W (B x)
  have hw := window_size h
  have qi := Number.const (Γ:=Γ) q
  have three := Number.const (Γ:=Γ) 3
  have first := oneHot qi (fun x i => base x + i.val) ((hb.up _).add qi.index)
  have second := oneHot hw (fun x i => base x + (q+i.val))
    ((hb.up w).add ((Number.const q).add hw.index))
  have third := oneHot hw (fun x i => base x + (q+w x+i.val))
    ((hb.up w).add (((qi.add hw).up w).add hw.index))
  have fourth := oneHot hw (fun x i => base x + (q+2*w x+i.val))
    ((hb.up w).add (((qi.add (scale 2 hw)).up w).add hw.index))
  have result := oneHot three (fun x i => base x + (q+6*w x+i.val))
    ((hb.up _).add (((qi.add (scale 6 hw)).up _).add three.index))
  have work := Emits.range hw (fun x i => Clauses.oneHot
      (fun j : Fin 3 => base x + (q+3*w x+3*i.val+j.val)))
    (oneHot (three.up w) (fun y j => base y.1 + (q+3*w y.1+3*y.2.val+j.val))
      (((hb.up w).up _).add
        (((((qi.add (scale 3 hw)).up w).add (scale 3 hw.index)).up _).add (three.up w).index)))
  exact ((((first.append second).append third).append fourth).append result).append work

theorem tape_cost (h : Number Γ B) (hb : Number Γ base) :
    Emits Γ (fun x => tapeFormula (B x) (base x)) := by
  have hw := window_size h
  refine Emits.range hw (fun x i => Clauses.oneHot (tapeId (B:=B x) (base x) i)) ?_
  have three := Number.const (Γ := Γ.extend (fun x => W (B x))) 3
  exact oneHot three (fun y j => base y.1 + 3*y.2.val+j.val)
    ((((hb.up _).add (scale 3 hw.index)).up _).add three.index)

theorem unsigned {a : X → Bits} {i : X → Nat} (ha : Build Γ a) (hi : Number Γ i) :
    Number Γ (fun x => (symbolIndex ((a x)[i x]?)).val) := by
  have zero := ha.atIndex hi none
  have one := ha.atIndex hi (some false)
  apply (zero.selectNum (Number.const 0) (one.selectNum (Number.const 1) (Number.const 2))).congr
  intro x
  cases (a x)[i x]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem read_input {a : X → Bits} {i : ∀ x, Coord (B x)}
    (ha : Build Γ a) (h : Number Γ B) (hi : Number Γ (fun x => (i x).val)) :
    Number Γ (fun x => (symbolIndex (cut (load (a x)) (i x))).val) := by
  apply ((hi.lt h).selectNum (Number.const 0) (unsigned ha (hi.sub h))).congr
  intro x
  simp only [cut,load,decide_eq_true_eq]
  by_cases e : (i x).val < B x
  · rw [ite_eq_left e,ite_eq_left (show pos (i x) < 0 by unfold pos; omega)]
    rfl
  · rw [ite_eq_right e,ite_eq_right (show ¬ pos (i x) < 0 by unfold pos; omega)]
    rw [show (pos (i x)).toNat = (i x).val - B x by unfold pos; omega]

theorem fixed_cost {a : X → Bits} (h : Number Γ B) (hb : Number Γ base) (ha : Build Γ a) :
    Emits Γ (fun x => fixed (B:=B x) (base x) (cut (load (a x)))) := by
  let w := fun x => W (B x)
  have hw := window_size h
  refine Emits.mapped hw (fun x i =>
    [⟨tapeId (B:=B x) (base x) i (symbolIndex (cut (load (a x)) i)),true⟩]) ?_
  have sym := read_input (B:=fun y : Indices w => B y.1) (i:=fun y => y.2)
    (ha.up w) (h.up w) hw.index
  exact Pieces.singleton (((hb.up w).add (scale 3 hw.index)).add sym) (Flag.const true)

theorem shape_sign {ell : X → Nat} {i : ∀ x, Coord (B x)}
    (h : Number Γ B) (hi : Number Γ (fun x => (i x).val)) (hl : Number Γ ell) :
    Flag Γ (fun x => !(decide (0 ≤ pos (i x) ∧ pos (i x) < (ell x : Int)))) := by
  apply (((h.le hi).and (hi.lt (h.add hl))).not).congr
  intro x
  have eq : (B x ≤ (i x).val ∧ (i x).val < B x + ell x) ↔
      (0 ≤ pos (i x) ∧ pos (i x) < (ell x : Int)) := by unfold pos; omega
  simp [← eq]

theorem length_cost {ell guard : X → Nat} (h : Number Γ B) (hb : Number Γ base)
    (hl : Number Γ ell) (hg : Number Γ guard) :
    Emits Γ (fun x => Clauses.guardFormula [⟨guard x,true⟩]
      (lengthFormula (B x) (base x) (ell x))) := by
  let w := fun x => W (B x)
  have hw := window_size h
  simp only [Clauses.guardFormula,lengthFormula,List.map_map,Function.comp_def]
  refine Emits.mapped hw _ ?_
  have sign := shape_sign (B:=fun y : Indices w => B y.1) (i:=fun y => y.2)
    (h.up w) hw.index (hl.up w)
  exact (Pieces.singleton (hg.up w) (Flag.const false)).append
    (Pieces.singleton (((hb.up w).add (scale 3 hw.index)).add (Number.const 0)) sign)

theorem bounded_cost {lb cap : X → Nat} (h : Number Γ B) (hb : Number Γ base)
    (hl : Number Γ lb) (hc : Number Γ cap) :
    Emits Γ (fun x => boundedLength (B x) (base x) (lb x) (cap x)) := by
  have top := hc.succ
  have idx := (hl.up _).add top.index
  exact (oneHot top (fun x i => lb x + i.val) idx).append
    (Emits.range top (fun x l => Clauses.guardFormula [⟨lb x+l.val,true⟩]
      (lengthFormula (B x) (base x) l.val))
      (length_cost (h.up _) (hb.up _) top.index idx))

end PvsNP.Printing
