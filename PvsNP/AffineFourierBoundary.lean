import PvsNP.AffineFourierProjected

/-! A compact affine system for the common annihilator of two
kernels. Only the zero seed and unit seeds are needed to test an
affine linear functional on every point of a normalized space. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly Unique)

def unitSeeds : Nat → List Bits
  | 0 => []
  | n+1 => (true::List.replicate n false)::(unitSeeds n).map (false::·)

theorem unit_seeds_length (n : Nat) : (unitSeeds n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unitSeeds,ih]

theorem unit_seed_width {n : Nat} {w : Bits} (h : w∈unitSeeds n) : w.length=n := by
  induction n generalizing w with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      simp [ih hv]

theorem dot_symm (s t : Bits) : dot s t=dot t s := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons b bs ih =>
    cases t with
    | nil => rfl
    | cons c cs => simp [dot,ih,Bool.and_comm]

theorem dot_right_zero (s : Bits) (n : Nat) : dot s (List.replicate n false)=false := by
  rw [dot_symm]
  exact zero_replicate_dot n s

theorem units_determine {n : Nat} {s a : Bits}
    (h : ∀ w∈unitSeeds n,dot s w=false) (ha : a.length=n) : dot s a=false := by
  induction n generalizing s a with
  | zero =>
    have z := List.length_eq_zero_iff.mp ha
    subst a
    cases s <;> rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons b bs =>
      cases a with
      | nil => simp at ha
      | cons c cs =>
        have hb := h (true::List.replicate n false) (by simp [unitSeeds])
        have hz : b=false := by simpa [dot,dot_right_zero] using hb
        have tail : ∀ w∈unitSeeds n,dot bs w=false := by
          intro w hw
          have q := h (false::w) (by
            apply List.mem_cons.mpr
            exact Or.inr (List.mem_map.mpr ⟨w,hw,rfl⟩))
          simpa [dot] using q
        have eq := ih tail (by simpa using ha : cs.length=n)
        simp [dot,hz,eq]

def seedList (n : Nat) : List Bits := List.replicate n false::unitSeeds n

theorem seed_width {n : Nat} {w : Bits} (h : w∈seedList n) : w.length=n := by
  rcases List.mem_cons.mp h with rfl | h
  · simp
  · exact unit_seed_width h

theorem seed_determines {n : Nat} {r : Row} {w : Bits}
    (h : ∀ a∈seedList n,evalForm r a=false) (hw : w.length=n) :
    evalForm r w=false := by
  have c := h (List.replicate n false) (by simp [seedList])
  have z : r.2=false := by simpa [evalForm,dot_right_zero] using c
  have u : ∀ a∈unitSeeds n,dot r.1 a=false := by
    intro a ha
    have q := h a (List.mem_cons.mpr (.inr ha))
    simpa [evalForm,z] using q
  simp [evalForm,z,units_determine u hw]

/-- At most free+1 rows, rather than all 2^free points. The zero
seed covers affine offsets as well as homogeneous kernels. -/
def dualRows (s : Space) : System :=
  (seedList s.key.free).map fun w => (s.key.run w,false)

theorem dual_rows_length (s : Space) : (dualRows s).length=s.key.free+1 := by
  simp [dualRows,seedList,unit_seeds_length]

theorem dual_rows_bounded {n : Nat} {s : Space} (hs : s.Valid n) :
    Bounded n (dualRows s) := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_of_eq (key_run_model hs w (seed_width hw)).1

theorem dual_rows_exact {n : Nat} {s : Space} {mask : Bits} (hs : s.Valid n) :
    Model (dualRows s) mask ↔ impliedRow s (mask,false)=true := by
  rw [implied_row_iff hs]
  constructor
  · intro m a len ma
    obtain ⟨w,wl,eq⟩ := space_covers hs len ma
    have h : ∀ v∈seedList s.key.free,evalForm (rowForm s (mask,false)) v=false := by
      intro v hv
      rw [row_form_eval]
      have q := m (s.key.run v,false) (List.mem_map.mpr ⟨v,hv,rfl⟩)
      change dot (s.key.run v) mask=false at q
      rw [dot_symm]
      exact q
    change dot mask a=false
    rw [←eq]
    have hzero := seed_determines h wl
    rw [row_form_eval] at hzero
    exact hzero
  · intro h r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    have q := key_run_model hs w (seed_width hw)
    have e := h _ q.1 q.2
    change dot mask (s.key.run w)=false at e
    change dot (s.key.run w) mask=false
    rw [dot_symm]
    exact e

def boundaryRows (p q : Space) : System := dualRows p++dualRows q

theorem boundary_rows_exact {n : Nat} {p q : Space} {s : Bits}
    (hp : p.Valid n) (hq : q.Valid n) :
    Model (boundaryRows p q) s ↔
      impliedRow p (s,false)=true ∧ impliedRow q (s,false)=true := by
  unfold boundaryRows
  constructor
  · intro h
    exact ⟨(dual_rows_exact hp).mp (fun r hr => h r (List.mem_append_left _ hr)),
      (dual_rows_exact hq).mp (fun r hr => h r (List.mem_append_right _ hr))⟩
  · rintro ⟨h1,h2⟩ r hr
    exact (List.mem_append.mp hr).elim ((dual_rows_exact hp).mpr h1 r) ((dual_rows_exact hq).mpr h2 r)

def boundarySpace (n : Nat) (p q : Space) : Option Space :=
  normalizeSpace n (boundaryRows p q)

theorem boundary_exists {n : Nat} {p q : Space} (hp : p.Valid n) (hq : q.Valid n) :
    ∃ s,boundarySpace n p q=some s ∧ s.Valid n ∧ Equiv n s.basis (boundaryRows p q) := by
  have hb := bounded_append (dual_rows_bounded hp) (dual_rows_bounded hq)
  cases e : boundarySpace n p q with
  | none =>
    have m : Model (boundaryRows p q) (List.replicate n false) := by
      intro r hr
      unfold boundaryRows at hr
      rcases List.mem_append.mp hr with hr | hr <;>
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr <;> exact dot_right_zero _ _
    have h := normalize_space_none hb e (List.replicate n false) (by simp)
    exact False.elim (h m)
  | some s =>
    obtain ⟨hv,eq,_⟩ := normalize_space_valid hb e
    exact ⟨s,rfl,hv,eq⟩

theorem boundary_length {n : Nat} {p q b : Space} {st : Poly}
    (hp : p.Valid n) (hq : q.Valid n)
    (e : boundarySpace n p q=some b)
    (fit : BooleanPolynomial.Fits n st) (unique : Unique st)
    (sup : Supported (fun s => impliedRow p (s,false)=true ∧ impliedRow q (s,false)=true) st) :
    st.length≤2^b.key.free := by
  obtain ⟨hb,eq,_⟩ := normalize_space_valid
    (bounded_append (dual_rows_bounded hp) (dual_rows_bounded hq)) e
  have nd : (st.map Prod.fst).Nodup := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr unique)
  have le := nd.length_le_of_subset (l₂:=models n b) (by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have len := fit t ht
    have m := (eq t.1 len).mpr ((boundary_rows_exact hp hq).mpr (sup t ht))
    apply List.mem_filter.mpr
    exact ⟨by rw [←len]; exact InterfaceTable.mem_words t.1,(system_test_exact _ _).mpr m⟩)
  simpa [models_length hb] using le

end PvsNP.CNF.Affine.Fourier
