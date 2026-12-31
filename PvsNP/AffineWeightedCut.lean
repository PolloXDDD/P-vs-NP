import PvsNP.AffineWeightedCharges

/-! Restrict weighted signed charges to an affine half without
enumerating witnesses or expanding multiplicities. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open Frontier (State value entryValue scalar compact)
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr total_add)

def rawCut (n : Nat) (r : Row) (st : State) : State :=
  st.filterMap fun t => (intersect n t.1 [r]).map fun s => (s,t.2)

theorem raw_cut_valid {n : Nat} {r : Row} {st : State}
    (hr : r.1.length≤n) (hs : Frontier.Valid n st) : Frontier.Valid n (rawCut n r st) := by
  intro t hm
  obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp hm
  cases h : intersect n u.1 [r] with
  | none => simp [h] at e
  | some s =>
    simp [h] at e
    subst t
    exact intersect_valid (hs u hu) (singleton_bounded hr) h

theorem raw_cut_value {n : Nat} {r : Row} {st : State} {a : Bits}
    (hr : r.1.length≤n) (hs : Frontier.Valid n st) (len : a.length=n) :
    value (rawCut n r st) a=if rowTest r a then value st a else 0 := by
  induction st with
  | nil => simp [rawCut,value]
  | cons t ts ih =>
    have q := intersect_exact (hs t (by simp)) (singleton_bounded hr) len
    rw [singleton_system_test] at q
    have tail : Frontier.Valid n ts := fun u hu => hs u (by simp [hu])
    unfold rawCut
    rw [List.filterMap_cons]
    cases e : intersect n t.1 [r] with
    | none =>
      rw [e] at q
      change false=(systemTest t.1.basis a && rowTest r a) at q
      change value (rawCut n r ts) a=_
      rw [ih tail,value]
      cases ep : rowTest r a <;> cases et : systemTest t.1.basis a <;>
        simp [ep,et,entryValue,indicator] at q ⊢
    | some u =>
      rw [e] at q
      change systemTest u.basis a=(systemTest t.1.basis a && rowTest r a) at q
      change value ((u,t.2)::rawCut n r ts) a=_
      rw [value,value,ih tail]
      simp only [entryValue,q]
      cases rowTest r a <;> cases systemTest t.1.basis a <;> simp [indicator]

def cut (n : Nat) (r : Row) (st : State) : State := compact (rawCut n r st)

theorem cut_valid {n : Nat} {r : Row} {st : State}
    (hr : r.1.length≤n) (hs : Frontier.Valid n st) : Frontier.Valid n (cut n r st) :=
  Frontier.compact_valid (raw_cut_valid hr hs)

theorem cut_value {n : Nat} {r : Row} {st : State} {a : Bits}
    (hr : r.1.length≤n) (hs : Frontier.Valid n st) (len : a.length=n) :
    value (cut n r st) a=if rowTest r a then value st a else 0 := by
  unfold cut
  rw [Frontier.compact_value (raw_cut_valid hr hs) len,raw_cut_value hr hs len]

theorem cut_length (n : Nat) (r : Row) (st : State) : (cut n r st).length≤st.length :=
  Nat.le_trans (Frontier.compact_length _) (List.length_filterMap_le _ _)

theorem cut_scalar {n : Nat} {r : Row} {st : State}
    (hr : r.1.length≤n) (hs : Frontier.Valid n st) :
    scalar st=scalar (cut n r st)+scalar (cut n (complementRow r) st) := by
  have hc : (complementRow r).1.length≤n := hr
  rw [Frontier.scalar_exact hs,Frontier.scalar_exact (cut_valid hr hs),
    Frontier.scalar_exact (cut_valid hc hs),←total_add]
  apply total_congr
  intro a len
  rw [cut_value hr hs len,cut_value hc hs len,complement_row_test]
  cases rowTest r a <;> simp

theorem cut_dominates {n : Nat} {r : Row} {es : Events} {st : State}
    (hr : r.1.length≤n) (he : Union.Valid n es) (hs : Frontier.Valid n st)
    (hd : Dominates n es st) : Dominates n (cutEvents n r es) (cut n r st) := by
  intro a len
  rw [cut_hit hr he len,cut_value hr hs len]
  cases e : rowTest r a
  · simp [indicator]
  · simpa [e] using hd a len

theorem dominates_scalar {n : Nat} {es : Events} {st : State}
    (hs : Frontier.Valid n st) (hd : Dominates n es st) :
    (↑(card n (hit es)):Int)≤scalar st := by
  rw [Frontier.scalar_exact hs]
  have e := Union.total_le n hd
  rw [total_filter_length] at e
  exact e

end PvsNP.CNF.Affine.Union.Weighted
