import PvsNP.Printing.Cases

/-! Exact enumeration of the local transition cases and all time rows. -/
set_option autoImplicit false
namespace PvsNP.Printing
open CNF Printer RowCNF Window StepCNF TraceCNF
variable {X : Type} {Γ : Context X} {B old new xb wb T start : X → Nat}

theorem step (m : Machine) (h : Number Γ B) (ho : Number Γ old) (hn : Number Γ new)
    (hx : Number Γ xb) (hw : Number Γ wb) :
    Emits Γ (fun x => stepFormula m (B x) (old x) (new x) (xb x) (wb x)) := by
  simp only [stepFormula,choices,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.flatMap_assoc,List.flatMap_map]
  refine Emits.append ((frozen m false h ho hn xb wb).append (frozen m true h ho hn xb wb)) ?_
  refine Emits.fixed (List.finRange m.q) _ (fun s => ?_)
  let w := fun x => W (B x)
  let w' := fun y : Indices w => w y.1
  let w'' := fun z : Indices w' => w' z.1
  have len := window_size h
  refine Emits.range len _ ?_
  refine Emits.range (len.up w) _ ?_
  refine Emits.range ((len.up w).up w') _ ?_
  refine Emits.fixed (List.finRange 3) _ (fun a => ?_)
  refine Emits.fixed (List.finRange 3) _ (fun v => ?_)
  refine Emits.fixed (List.finRange 3) _ (fun d => ?_)
  exact running m s a v d
    (B:=fun t : Indices w'' => B t.1.1.1)
    (i:=fun t => t.1.1.2) (j:=fun t => t.1.2) (k:=fun t => t.2)
    (((h.up w).up w').up w'') (((ho.up w).up w').up w'') (((hn.up w).up w').up w'')
    (((hx.up w).up w').up w'') (((hw.up w).up w').up w'')
    ((len.index.up w').up w'') ((len.up w).index.up w'') ((len.up w).up w').index

theorem rows (q : Nat) (h : Number Γ B) (ht : Number Γ T) (hs : Number Γ start) :
    Emits Γ (fun x => rowsFormula q (B x) (T x) (start x)) := by
  unfold rowsFormula
  refine Emits.range ht.succ _ ?_
  exact row_cost q (h.up _) (row_base q (h.up _) (hs.up _) ht.succ.index)

theorem edges (m : Machine) (h : Number Γ B) (ht : Number Γ T) (hs : Number Γ start)
    (hx : Number Γ xb) (hw : Number Γ wb) :
    Emits Γ (fun x => edgesFormula m (B x) (T x) (start x) (xb x) (wb x)) := by
  unfold edgesFormula
  refine Emits.range ht _ ?_
  exact step m (h.up T) (row_base m.q (h.up T) (hs.up T) ht.index)
    (row_base m.q (h.up T) (hs.up T) ht.index.succ) (hx.up T) (hw.up T)

theorem accept (q : Nat) (h : Number Γ B) (hb : Number Γ old) :
    Emits Γ (fun x => acceptFormula q (B x) (old x)) :=
  Emits.unit (hb.add (((Number.const q).add (scale 6 (window_size h))).add
    (Number.const (symbolIndex (some true)).val))) (Flag.const true)

theorem trace (m : Machine) (h : Number Γ B) (ht : Number Γ T) (hs : Number Γ start)
    (hx : Number Γ xb) (hw : Number Γ wb) :
    Emits Γ (fun x => traceFormula m (B x) (T x) (start x) (xb x) (wb x)) :=
  (((rows m.q h ht hs).append (edges m h ht hs hx hw)).append
    (fixed_snapshot m h (row_base m.q h hs (Number.const 0)))).append
      (accept m.q h (row_base m.q h hs ht))

end PvsNP.Printing
