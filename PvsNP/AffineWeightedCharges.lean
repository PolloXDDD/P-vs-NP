import PvsNP.AffineWeightedTable

/-! Integrate the signed levels into a single canonical state.
The signed scalar can cancel whole intersections across ranks. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open Frontier (Entry State value entryValue scalar compact)
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr total_add)

def scale (c : Int) (st : State) : State := st.map fun t => (t.1,c*t.2)

theorem scale_valid {n : Nat} {st : State} (h : Frontier.Valid n st) (c : Int) :
    Frontier.Valid n (scale c st) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact h u hu

theorem scale_value (c : Int) (st : State) (a : Bits) :
    value (scale c st) a=c*value st a := by
  induction st with
  | nil => simp [scale,value]
  | cons t ts ih =>
    change entryValue (t.1,c*t.2) a+value (scale c ts) a=c*(entryValue t a+value ts a)
    rw [ih,Int.mul_add]
    simp [entryValue,Int.mul_assoc]

def integrate (k : Nat) (st : State) : List State → State
  | [] => st
  | row::rest => integrate (k+1) (compact (st++scale (sign k) row)) rest

theorem integrate_spec {n : Nat} {es : Events} (he : Union.Valid n es)
    (k d : Nat) (st : State) (hs : Frontier.Valid n st)
    (eq : ∀ a : Bits,a.length=n → value st a=alt (multiplicity es a) k) :
    Frontier.Valid n (integrate k st (wlist n es k d)) ∧
      ∀ a : Bits,a.length=n → value (integrate k st (wlist n es k d)) a=alt (multiplicity es a) (k+d) := by
  induction d generalizing k st with
  | zero => exact ⟨hs,eq⟩
  | succ d ih =>
    have h : Frontier.Valid n (st++scale (sign k) (wlevel n es k)) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hs t ht
      · exact scale_valid (wlevel_valid he k) _ t ht
    have e : ∀ a : Bits,a.length=n →
        value (compact (st++scale (sign k) (wlevel n es k))) a=alt (multiplicity es a) (k+1) := by
      intro a len
      rw [Frontier.compact_value h len,Frontier.value_append,scale_value,eq _ len,wlevel_value he a len k,alt]
    have q := ih (k+1) _ (Frontier.compact_valid h) e
    have idx : k+1+d=k+(d+1) := by omega
    simpa only [wlist,integrate,idx] using q

def signedState (n k : Nat) (es : Events) : State := integrate 0 [] (table n k es)

theorem signed_state_spec {n : Nat} {es : Events} (he : Union.Valid n es) (k : Nat) :
    Frontier.Valid n (signedState n k es) ∧
      ∀ a : Bits,a.length=n → value (signedState n k es) a=alt (multiplicity es a) k := by
  unfold signedState
  rw [table_exact]
  simpa only [Nat.zero_add] using integrate_spec he 0 k [] (by intro t h; contradiction)
    (by intro a len; rfl)

theorem signed_state_scalar {n : Nat} {es : Events} (he : Union.Valid n es) (k : Nat) :
    scalar (signedState n k es)=(↑(positiveMass n es k):Int)-↑(negativeMass n es k) := by
  obtain ⟨hv,h⟩ := signed_state_spec he k
  obtain ⟨hp,hn⟩ := signed_levels_valid he k
  rw [Frontier.scalar_exact hv]
  change total n (value (signedState n k es))=Int.ofNat (Union.mass (signedLevels n es k).1)-Int.ofNat (Union.mass (signedLevels n es k).2)
  rw [←mass_total hp,←mass_total hn]
  have e : total n (value (signedState n k es))+
      total n (fun a => Int.ofNat (multiplicity (signedLevels n es k).2 a))=
      total n (fun a => Int.ofNat (multiplicity (signedLevels n es k).1 a)) := by
    rw [←total_add]
    apply total_congr
    intro a len
    rw [h a len,←signed_levels_value he k a len]
    omega
  omega

def Dominates (n : Nat) (es : Events) (st : State) : Prop :=
  ∀ a : Bits,a.length=n → indicator (hit es a)≤value st a

theorem signed_state_dominates {n k : Nat} {es : Events} (he : Union.Valid n es)
    (h : k%2=1 ∨ level n es k=[]) : Dominates n es (signedState n k es) := by
  intro a len
  rw [(signed_state_spec he k).2 a len]
  change (if hit es a then 1 else 0 : Int)≤_
  rw [←hit_indicator]
  rcases h with odd | empty
  · exact alt_upper _ _ odd
  · rw [alt_exact ((level_empty_iff he k).mp empty a len)]
    exact Int.le_refl _

end PvsNP.CNF.Affine.Union.Weighted
