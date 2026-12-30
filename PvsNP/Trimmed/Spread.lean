import PvsNP.Trimmed.Deletion

/-!
High charges cannot be confined to repeated visits at a few cuts.
Count the boundaries having a selected event, rather than merely
counting the events themselves.
-/
set_option autoImplicit false
namespace PvsNP.Trimmed
open TimeSpace Cumulative CNF

theorem mem_step {m : Machine} {x : Bits} {c : Config m.q}
    {u : Fin m.q} {a : Symbol} {i j k : Move} (step : act m x c = .step u a i j k)
    (ps : List Nat) (t v : Nat) :
    let d := c.advance u a i j k
    v ∈ events m x ps (t+1) c ↔
      (v = 1 ∧ ∃ p ∈ ps, rightOf p c.input ≠ rightOf p d.input) ∨
      ∃ w ∈ events m x ps t d, w+1 = v := by
  rw [events,step]
  dsimp only
  split
  next h =>
    simp only [List.any_eq_true,bne_iff_ne] at h
    simp [h]
  next h =>
    simp only [List.any_eq_true,bne_iff_ne] at h
    simp [h]

theorem mem_events (m : Machine) (x : Bits) (ps : List Nat) (t : Nat) (c : Config m.q)
    (v : Nat) :
    v ∈ events m x ps t c ↔ ∃ p ∈ ps, v ∈ events m x [p] t c := by
  induction t generalizing c v with
  | zero => simp [events]
  | succ t ih =>
    cases h : act m x c with
    | halt => simp [events,h]
    | step u a i j k =>
      simp only [mem_step h,ih,List.mem_singleton,exists_eq_left]
      constructor
      · rintro (⟨eq,p,hp,ne⟩ | ⟨w,⟨p,hp,mem⟩,eq⟩)
        · exact ⟨p,hp,.inl ⟨eq,ne⟩⟩
        · exact ⟨p,hp,.inr ⟨w,mem,eq⟩⟩
      · rintro ⟨p,hp,(⟨eq,ne⟩ | ⟨w,mem,eq⟩)⟩
        · exact .inl ⟨eq,p,hp,ne⟩
        · exact .inr ⟨w,⟨p,hp,mem⟩,eq⟩

theorem times_subset {ps qs : List Nat} (sub : ps ⊆ qs) (m : Machine) (x : Bits) (t : Nat) :
    times m x ps t ⊆ times m x qs t := by
  intro v hv
  obtain ⟨p,hp,h⟩ := (mem_events ..).mp hv
  exact (mem_events ..).mpr ⟨p,sub hp,h⟩

def hit (m : Machine) (x : Bits) (t : Nat) (E : Nat → Bool) (p : Nat) : Bool :=
  (times m x [p] t).any E

namespace Sample
variable {ss : List Scheme} {n : Nat} (a : Sample ss n)

/-- Each boundary occurs once, even if selected events recur. -/
def sites (m : Machine) (t : Nat) (E : Nat → Bool) :=
  (boundaries a.k n).filter (hit m a.input t E)

theorem sites_nodup (m : Machine) (t : Nat) (E : Nat → Bool) :
    (a.sites m t E).Nodup := (List.nodup_range' 1).filter _

theorem mem_sites {m : Machine} {t p : Nat} {E : Nat → Bool} :
    p ∈ a.sites m t E ↔ p ∈ boundaries a.k n ∧
      ∃ i ∈ times m a.input [p] t, E i = true := by
  simp only [sites,List.mem_filter,hit,List.any_eq_true]

/-- Charge all boundaries that lack a selected crossing. -/
theorem outside_sites {s : Scheme} (hs : s ∈ ss)
    {m : Machine} (ok : Eligible m n) (yes : AcceptsYes m n)
    {t : Nat} (reject : m.eval a.input [] t = some false)
    {w : Nat → Nat} (cost : Covers s m a.input (2*clock m n a.k) t {state := m.start} w)
    (E : Nat → Bool) (B : Nat) (small : ∀ i ∈ a.visits m t, E i = false → w i ≤ B) :
    depth a.k * (middle a.k n - (a.sites m t E).length) ≤
      B * (kept E (a.visits m t)).length := by
  let ps := kept (hit m a.input t E) (boundaries a.k n)
  have sub : ps ⊆ boundaries a.k n := List.filter_sublist.subset
  have part : (a.sites m t E).length + ps.length = middle a.k n := by
    have e := DecisionDiagram.partition_length (hit m a.input t E) (boundaries a.k n)
    rw [boundaries,List.length_range'] at e
    exact e
  have all (i : Nat) (hi : i ∈ times m a.input ps t) :
      i ∈ kept E (a.visits m t) := by
    refine List.mem_filter.mpr ⟨times_subset sub m a.input t hi,?_⟩
    obtain ⟨p,hp,h⟩ := (mem_events ..).mp hi
    have no := (List.mem_filter.mp hp).2
    cases e : E i with
    | false => rfl
    | true =>
      have yes : hit m a.input t E p = true := List.any_eq_true.mpr ⟨i,h,e⟩
      simp [yes] at no
  have nd : (times m a.input ps t).Nodup :=
    (List.nodup_range' 1).sublist (events_sublist ..)
  have le := nd.length_le_of_subset (fun {i} hi => all i hi)
  rw [show middle a.k n - (a.sites m t E).length = ps.length by omega]
  apply Nat.le_trans (local_bound a.scale a.good.member (a.good.long s hs)
    (a.control ok) yes reject ps sub ((List.nodup_range' 1).filter _) cost)
  apply Nat.le_trans _ (Nat.mul_le_mul_left B le)
  apply capped_upper
  intro i hi
  obtain ⟨mem,he⟩ := List.mem_filter.mp (all i hi)
  exact small i mem (by simpa using he)

theorem spread {s : Scheme} (hs : s ∈ ss)
    {m : Machine} (ok : Eligible m n) (yes : AcceptsYes m n)
    {t : Nat} (reject : m.eval a.input [] t = some false)
    {w : Nat → Nat} (cost : Covers s m a.input (2*clock m n a.k) t {state := m.start} w)
    (E : Nat → Bool) (B : Nat) (small : ∀ i ∈ a.visits m t, E i = false → w i ≤ B)
    (short : 1024 * (B * (a.visits m t).length) * n.log2 < n*n) :
    middle a.k n < 2 * (a.sites m t E).length ∧ n/4 < (a.sites m t E).length := by
  have upper := Nat.le_trans (a.outside_sites hs ok yes reject cost E B small)
    (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
  have many : middle a.k n < 2 * (a.sites m t E).length := by
    apply Nat.lt_of_not_ge
    intro few
    have loss := Nat.mul_le_mul_left (depth a.k)
      (show middle a.k n ≤ 2 * (middle a.k n - (a.sites m t E).length) by omega)
    rw [Nat.mul_left_comm] at loss
    exact Nat.not_le_of_lt short (Nat.le_trans (depth_square a.scale)
      (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨many,by have := a.scale.bounds.2.2.1; omega⟩

end Sample
end PvsNP.Trimmed
