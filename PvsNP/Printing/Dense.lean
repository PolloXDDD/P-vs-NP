import PvsNP.Printing.Lookup

/-!
Two passes yield exactly CNF.denseCode. The first pass prints all indices
in order, with repetitions. The second pass performs a verified lookup
for each literal, then prints the ordinary unary-return code.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open Printer CNF PolyBounds
variable {X : Type} {Γ : Context X} {d : X → List Nat} {f : X → Formula}

theorem Available.index {i : X → Nat} (hd : Available Γ d) (hi : Number Γ i) :
    Number Γ (fun x => (d x).idxOf (i x)) := by
  obtain ⟨p,hp,lp,D⟩ := hd
  obtain ⟨q,hq,_,I⟩ := hi.word.append (Build.const [false])
  refine ⟨_,add (add (add (add (const 1) hp) hq) (const 1))
      (add (mul (const 6) hp) (const 1)),fun x => ?_,fun o loc ho => ?_⟩
  · rw [unary_length]
    exact Nat.le_trans List.idxOf_le_length
      (Nat.le_trans (names_length (d x)) (Nat.le_trans (lp x) (by omega)))
  obtain ⟨dc,dc'⟩ := D (o+1) loc (fun v => Nat.lt_succ_of_lt (ho v))
  obtain ⟨ic,ic'⟩ := I (o+2) loc (fun v => Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (ho v)))
  refine ⟨.seq (.seq (.seq (.seq (.assign o .clear) dc) ic)
    (.assign (o+3) (.copy (o+2)))) (search o),fun x s hs => ?_⟩
  let u := set s o []
  have init : Runs (.assign o .clear) s u 1 := .assign _ _ _
  have ku : Keeps o s u := Keeps.write _ (Nat.le_refl _)
  obtain ⟨v,rv,kv,ev⟩ := dc' x u (hs.keep ho ku)
  have ksv := ku.trans (kv.restrict (by omega))
  obtain ⟨w,rw',kw,ew⟩ := ic' x v (hs.keep ho ksv)
  have ksw := ksv.trans (kw.restrict (by omega))
  let a := set w (o+3) (w (o+2))
  have ra : Runs (.assign (o+3) (.copy (o+2))) w a 1 := .assign _ _ _
  have ka : Keeps (o+3) w a := Keeps.write _ (Nat.le_refl _)
  have data : a (o+1) = dictionary (d x) := by
    rw [ka _ (by omega),kw _ (by omega),ev]
  have save : a (o+2) = field (i x) := (ka _ (by omega)).trans ew
  have cur : a (o+3) = field (i x) := (set_same _ _ _).trans ew
  obtain ⟨t,r,k,e⟩ := search_ok o (i x) (d x) a data save cur
  have l : (dictionary (d x)).length ≤ p (Γ.size x) := lp x
  refine ⟨t,(((init.seq rv).seq rw').seq ra).seq (r.weaken (by omega)),
    (ksw.trans (ka.restrict (by omega))).trans k,?_⟩
  rw [e,ka o (by omega),kw o (by omega),kv o (by omega),show u o = [] from set_same _ _ _,
    List.append_nil]

def renamed : Format where
  finish := [false]
  put ns l := litCode (renameLit ns.idxOf l)
  cost hd hi hb := literal_cost (hd.index hi) hb

theorem renamed_eq (F : Formula) : renamed.print (names F) F = denseCode F := by
  unfold Format.print Format.line denseCode dense rename formulaCode
  rw [List.flatMap_map]
  simp only [renamed,clauseCode,List.flatMap_map]

theorem Emits.dense_code (h : Emits Γ f) : Build Γ (fun x => denseCode (f x)) :=
  (h renamed (fun x => names (f x)) h.names_code).congr fun x => renamed_eq (f x)

end PvsNP.Printing
