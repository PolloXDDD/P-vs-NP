import PvsNP.AffineDual

/-! Independently check a dual mask by XORing its selected original
equations. The checker does not perform Gaussian elimination. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Dual
open ParityProjection (value parity)

def pick {α : Type} : List α → Bits → List α
  | x::xs,b::bs => if b then x::pick xs bs else pick xs bs
  | _,_ => []

theorem pick_subset {α : Type} (xs : List α) (mask : Bits) : pick xs mask ⊆ xs := by
  induction xs generalizing mask with
  | nil => simp [pick]
  | cons x xs ih =>
    cases mask with
    | nil => simp [pick]
    | cons b bs =>
      cases b with
      | false =>
        intro y h
        exact List.mem_cons.mpr (.inr (ih bs h))
      | true =>
        intro y h
        rcases List.mem_cons.mp h with eq|hm
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons.mpr (.inr (ih bs hm))

theorem pick_length {α : Type} (xs : List α) (mask : Bits) :
    (pick xs mask).length≤xs.length := by
  induction xs generalizing mask with
  | nil => simp [pick]
  | cons x xs ih =>
    cases mask with
    | nil => simp [pick]
    | cons b bs =>
      cases b <;> simp [pick] <;> have h := ih bs <;> omega

theorem pick_map {α β : Type} (f : α → β) (xs : List α) (mask : Bits) :
    pick (xs.map f) mask=(pick xs mask).map f := by
  induction xs generalizing mask with
  | nil => simp [pick]
  | cons x xs ih =>
    cases mask with
    | nil => simp [pick]
    | cons b bs => cases b <;> simp [pick,ih]

theorem dot_pick {α : Type} (xs : List α) (mask : Bits) (f : α → Bool) :
    dot mask (xs.map f)=parity ((pick xs mask).map f) := by
  induction xs generalizing mask with
  | nil => cases mask <;> rfl
  | cons x xs ih =>
    cases mask with
    | nil => rfl
    | cons b bs => cases b <;> simp [pick,dot,parity,ih]

theorem sum_value (rs : System) (i : Nat) :
    value (sumRows rs).1 i=parity (column rs i) := by
  induction rs with
  | nil => simp [sumRows,column,parity,value_nil]
  | cons r rs ih =>
    simp [sumRows,addRow,value_add,column,parity,ih]

theorem sum_rhs (rs : System) : (sumRows rs).2=parity (charges rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sumRows,addRow,charges,parity,ih]

theorem sum_bounded {n : Nat} {rs : System} (h : Bounded n rs) :
    (sumRows rs).1.length≤n := by
  induction rs with
  | nil => simp [sumRows]
  | cons r rs ih =>
    change (addBits r.1 (sumRows rs).1).length≤n
    rw [add_bits_length]
    exact Nat.max_le.mpr ⟨h r (by simp),ih (fun t ht => h t (by simp [ht]))⟩

theorem value_outside (w : Bits) (i : Nat) (h : w.length≤i) : value w i=false := by
  simp [value,List.getElem?_eq_none h]

theorem all_false (w : Bits) (h : ∀ i, value w i=false) : w.all (fun b => !b)=true := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have hb : b=false := h 0
    have hs : ∀ i, value bs i=false := fun i => h (i+1)
    simp [hb,ih hs]

def verify (n : Nat) (rs : System) (mask : Bits) : Bool :=
  mask.length==rs.length &&
    (List.range n).all (fun i => !(dot mask (column rs i))) &&
    dot mask (charges rs)

theorem cert_verify {n : Nat} {rs : System} {mask : Bits} (h : Certificate rs mask) :
    verify n rs mask=true := by
  simp [verify,h.1,List.all_eq_true,h.2.1,h.2.2]

theorem verified_certificate {n : Nat} {rs : System} {mask : Bits} (bd : Bounded n rs)
    (h : verify n rs mask=true) : Certificate rs mask := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨len,cols⟩ := Bool.and_eq_true_iff.mp h₁
  refine ⟨by simpa using len,fun i => ?_,h₂⟩
  by_cases lt : i<n
  · have z := List.all_eq_true.mp cols i (List.mem_range.mpr lt)
    simpa using z
  · rw [column,dot_pick]
    change parity (column (pick rs mask) i)=false
    rw [←sum_value]
    exact value_outside _ i (Nat.le_trans
      (sum_bounded (fun r hr => bd r (pick_subset rs mask hr))) (by omega))

theorem selected_contradiction {rs : System} {mask : Bits} (h : Certificate rs mask) :
    contradiction (pick rs mask)=true := by
  have zero : ∀ i, value (sumRows (pick rs mask)).1 i=false := by
    intro i
    rw [sum_value, column,←dot_pick]
    exact h.2.1 i
  have rhs : (sumRows (pick rs mask)).2=true := by
    rw [sum_rhs,charges,←dot_pick]
    exact h.2.2
  exact Bool.and_eq_true_iff.mpr ⟨all_false _ zero,rhs⟩

theorem certificate_sound {rs : System} {mask : Bits} (h : Certificate rs mask) :
    ∀ a, ¬ Model rs a := by
  intro a m
  exact contradiction_sound (selected_contradiction h) a
    (fun r hr => m r (pick_subset rs mask hr))

theorem verify_sound {n : Nat} {rs : System} {mask : Bits} (bd : Bounded n rs)
    (h : verify n rs mask=true) : ∀ a, ¬ Model rs a :=
  certificate_sound (verified_certificate bd h)

theorem generated_verified {n : Nat} {rs : System} {mask : Bits}
    (bd : Bounded n rs) (h : generate n rs=some mask) : verify n rs mask=true :=
  cert_verify (generated_certificate bd h)

theorem verifier_complete {n : Nat} {rs : System} (bd : Bounded n rs) :
    (∃ mask,verify n rs mask=true) ↔ ¬ ∃ a : Bits,a.length=n ∧ Model rs a := by
  constructor
  · rintro ⟨mask,h⟩ ⟨a,_,m⟩
    exact verify_sound bd h a m
  · intro no
    obtain ⟨mask,h⟩ := (generate_iff_unsat bd).mpr no
    exact ⟨mask,generated_verified bd h⟩

end PvsNP.CNF.Affine.Dual
