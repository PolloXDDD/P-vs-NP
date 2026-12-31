import PvsNP.AffineWeightedWitness

/-! Count stored canonical entries and Gaussian intersection requests,
rather than treating an integer multiplicity as repeated entries. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open Frontier (State compact)

theorem length_le_mass {st : State} (h : ∀ t∈st,t.2≠0) : st.length≤Frontier.mass st := by
  induction st with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have nz := h t (by simp)
    have tail := ih (fun u hu => h u (by simp [hu]))
    have p : 0<t.2.natAbs := Int.natAbs_pos.mpr nz
    simp only [List.length_cons,Frontier.mass]
    omega

theorem wlevel_length (n : Nat) (es : Events) (k : Nat) :
    (wlevel n es k).length≤binom es.length (k+1) := by
  apply Nat.le_trans _ (wlevel_mass n es k)
  apply length_le_mass
  cases es with
  | nil => intro t h; contradiction
  | cons s es => cases k <;> exact fun _ h => Frontier.compact_nonzero h

def entries (t : List State) : Nat := (t.map List.length).sum

theorem wlist_snoc (n : Nat) (es : Events) (i d : Nat) :
    wlist n es i (d+1)=wlist n es i d++[wlevel n es (i+d)] := by
  induction d generalizing i with
  | zero => simp [wlist]
  | succ d ih =>
    change wlevel n es i::wlist n es (i+1) (d+1)=_
    rw [ih]
    have e : i+1+d=i+(d+1) := by omega
    rw [e]
    rfl

theorem entries_bound (n d : Nat) (es : Events) :
    entries (wlist n es 0 d)≤binomSum es.length d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [wlist_snoc,Nat.zero_add,binomSum]
    change ((_++[wlevel n es d]).map List.length).sum≤_
    rw [List.map_append,List.sum_append]
    change entries (wlist n es 0 d)+((wlevel n es d).length+0)≤_
    exact Nat.add_le_add ih (by simpa using wlevel_length n es d)

def extensionCost (prev : State) : List State → Nat
  | [] => 0
  | cs::rest => prev.length+extensionCost cs rest

theorem extension_cost (n : Nat) (es : Events) (i d : Nat) :
    extensionCost (wlevel n es i) (wlist n es (i+1) d)=entries (wlist n es i d) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change (wlevel n es i).length+extensionCost (wlevel n es (i+1)) (wlist n es (i+1+1) d)=
      (wlevel n es i).length+entries (wlist n es (i+1) d)
    rw [ih]

/-- Return the table, exact count of requested intersections, and
maximum total number of stored entries in any suffix table. -/
def measured (n depth : Nat) : Events → List State × Nat × Nat
  | [] => (List.replicate depth [],0,0)
  | s::es =>
    let (prev,c,peak) := measured n depth es
    match prev with
    | [] => ([],c,peak)
    | first::rest =>
      let t := compact ((s,1)::first)::extend n s first rest
      (t,c+extensionCost first rest,max peak (entries t))

theorem measured_table (n depth : Nat) (es : Events) :
    (measured n depth es).1=table n depth es := by
  induction es with
  | nil => rfl
  | cons s es ih =>
    unfold measured table
    cases e : measured n depth es with
    | mk prev pair =>
      rcases pair with ⟨c,peak⟩
      rw [e] at ih
      change prev=table n depth es at ih
      rw [←ih]
      cases prev <;> rfl

theorem measured_budget (n d : Nat) (es : Events) :
    (measured n (d+1) es).2.1+es.length≤binomSum es.length (d+1) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons s es ih =>
    have eq := measured_table n (d+1) es
    rw [table_exact] at eq
    unfold measured
    cases e : measured n (d+1) es with
    | mk prev pair =>
      rcases pair with ⟨c,peak⟩
      rw [e] at eq ih
      change prev=wlist n es 0 (d+1) at eq
      subst prev
      change c+extensionCost (wlevel n es 0) (wlist n es 1 d)+(es.length+1)≤_
      rw [extension_cost,List.length_cons,binom_sum_succ]
      have h := entries_bound n d es
      change c+es.length≤binomSum es.length (d+1) at ih
      omega

theorem extension_le_entries (prev : State) (rest : List State) :
    extensionCost prev rest≤entries (prev::rest) := by
  induction rest generalizing prev with
  | nil => exact Nat.zero_le _
  | cons cs rest ih =>
    change prev.length+extensionCost cs rest≤prev.length+entries (cs::rest)
    exact Nat.add_le_add_left (ih cs) _

theorem measured_peak (n d : Nat) (es : Events) :
    entries (measured n d es).1≤(measured n d es).2.2 := by
  induction es with
  | nil =>
    change entries (List.replicate d [])≤0
    simp [entries]
  | cons s es ih =>
    unfold measured
    cases e : measured n d es with
    | mk prev pair =>
      rcases pair with ⟨c,peak⟩
      cases prev with
      | nil => exact Nat.zero_le _
      | cons first rest => exact Nat.le_max_right _ _

/-- If the largest canonical suffix table has B entries, at most
m*B intersection requests were made. This is not a bit-time bound. -/
theorem measured_width_budget (n d : Nat) (es : Events) :
    (measured n d es).2.1≤es.length*(measured n d es).2.2 := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons s es ih =>
    have peakBound := measured_peak n d es
    unfold measured
    cases e : measured n d es with
    | mk prev pair =>
      rcases pair with ⟨c,peak⟩
      rw [e] at peakBound ih
      change entries prev≤peak at peakBound
      change c≤es.length*peak at ih
      cases prev with
      | nil =>
        change c≤(es.length+1)*peak
        exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by omega))
      | cons first rest =>
        let next := compact ((s,1)::first)::extend n s first rest
        change c+extensionCost first rest≤(es.length+1)*max peak (entries next)
        have bound := Nat.le_trans (extension_le_entries first rest) peakBound
        have le := Nat.mul_le_mul_left es.length (Nat.le_max_left peak (entries next))
        rw [Nat.add_mul,Nat.one_mul]
        have p := Nat.le_max_left peak (entries next)
        omega


theorem signed_scale_mass (k : Nat) (st : State) :
    Frontier.mass (scale (sign k) st)=Frontier.mass st := by
  induction st with
  | nil => rfl
  | cons t ts ih =>
    change (sign k*t.2).natAbs+Frontier.mass (scale (sign k) ts)=_
    rw [ih]
    unfold sign
    split <;> simp [Frontier.mass,Int.natAbs_neg]

def weightSum (t : List State) : Nat := (t.map Frontier.mass).sum

theorem integrate_mass (k : Nat) (st : State) (t : List State) :
    Frontier.mass (integrate k st t)≤Frontier.mass st+weightSum t := by
  induction t generalizing k st with
  | nil => simp [integrate,weightSum]
  | cons row rest ih =>
    change Frontier.mass (integrate (k+1) (compact (st++scale (sign k) row)) rest)≤
      Frontier.mass st+(Frontier.mass row+weightSum rest)
    have h := ih (k+1) (compact (st++scale (sign k) row))
    have m := Frontier.compact_mass (st++scale (sign k) row)
    rw [Frontier.mass_append,signed_scale_mass] at m
    omega

theorem weight_sum_bound (n d : Nat) (es : Events) :
    weightSum (wlist n es 0 d)≤binomSum es.length d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [wlist_snoc,Nat.zero_add,binomSum]
    change ((_++[wlevel n es d]).map Frontier.mass).sum≤_
    rw [List.map_append,List.sum_append]
    change weightSum (wlist n es 0 d)+(Frontier.mass (wlevel n es d)+0)≤_
    exact Nat.add_le_add ih (by simpa using wlevel_mass n es d)

theorem signed_mass_bound (n k : Nat) (es : Events) :
    Frontier.mass (signedState n k es)≤binomSum es.length k := by
  unfold signedState
  rw [table_exact]
  have h := integrate_mass 0 [] (wlist n es 0 k)
  change Frontier.mass (integrate 0 [] (wlist n es 0 k))≤0+weightSum (wlist n es 0 k) at h
  rw [Nat.zero_add] at h
  exact Nat.le_trans h (weight_sum_bound n k es)

theorem binom_sum_full (m : Nat) : binomSum m m+1=2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [binom_sum_succ,binomSum,binom_zero (by omega : m<m+1),Nat.add_zero,Nat.pow_succ]
    omega

theorem full_signed_coefficient {n : Nat} {es : Events} {t : Frontier.Entry}
    (ht : t∈signedState n es.length es) : t.2.natAbs<2^es.length := by
  have h := Nat.le_trans (Frontier.coeff_le_mass ht) (signed_mass_bound n es.length es)
  have e := binom_sum_full es.length
  omega

end PvsNP.CNF.Affine.Union.Weighted
