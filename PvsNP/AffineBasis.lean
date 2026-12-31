import PvsNP.AffineCanonical

/-! Keep at most one row per pivot of a verified plan. The resulting
triangular system is equimodel with the input and contains at most n
rows of width n, regardless of how many equations were intersected. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

def shiftRow (r : Row) : Row := (false::r.1,r.2)

def Plan.basis : Plan → System
  | .done => []
  | .free t => t.basis.map shiftRow
  | .pivot r t => r::t.basis.map shiftRow

theorem shift_row_exact (r : Row) (b : Bool) (a : Bits) :
    Holds (shiftRow r) (b::a) ↔ Holds r a := by
  simp [Holds,shiftRow,dot]

theorem shifted_model (rs : System) (b : Bool) (a : Bits) :
    Model (rs.map shiftRow) (b::a) ↔ Model rs a := by
  constructor
  · intro m r hr
    exact (shift_row_exact r b a).mp (m _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · intro m r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (shift_row_exact s b a).mpr (m s hs)

theorem model_cons (r : Row) (rs : System) (a : Bits) :
    Model (r::rs) a ↔ Holds r a ∧ Model rs a := by
  constructor
  · intro h
    exact ⟨h r (by simp),fun s hs => h s (by simp [hs])⟩
  · rintro ⟨h,m⟩ s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact m s hs

theorem Plan.basis_count (p : Plan) : p.basis.length+p.freeCount=p.width := by
  induction p with
  | done => rfl
  | free t ih => simp [Plan.basis,Plan.freeCount,Plan.width,←Nat.add_assoc,ih]
  | pivot r t ih => simp [Plan.basis,Plan.freeCount,Plan.width]; omega

theorem Plan.basis_bound (p : Plan) : p.basis.length≤p.width := by
  have h := p.basis_count
  omega

theorem basis_exact {n : Nat} {rs : System} {p : Plan}
    (h : Bounded n rs) (e : buildPlan n rs=some p) :
    Bounded n p.basis ∧ Equiv n p.basis rs := by
  induction n generalizing rs p with
  | zero =>
    unfold buildPlan at e
    split at e
    next yes =>
      have eq := Option.some.inj e
      subst p
      refine ⟨by simp [Bounded,Plan.basis],?_⟩
      intro a len
      have an := List.length_eq_zero_iff.mp len
      subst a
      constructor
      · intro _ r hr
        have rhs : r.2=false := by simpa using List.all_eq_true.mp yes r hr
        have rz := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h r hr))
        simp [Holds,rz,dot,rhs]
      · intro _
        simp [Model,Plan.basis]
    next => contradiction
  | succ n ih =>
    have rb := select_bounded h
    unfold buildPlan at e
    cases ep : select rs with
    | none =>
      rw [ep] at rb
      simp only [ep] at e
      cases et : buildPlan n (reduce rs none) with
      | none => simp [et] at e
      | some t =>
        simp only [et,Option.map_some,Option.some.injEq] at e
        subst p
        have q := ih rb et
        constructor
        · intro r hr
          obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
          have le := q.1 s hs
          simp [shiftRow]
          omega
        · intro a len
          cases a with
          | nil => simp at len
          | cons b a =>
            have al : a.length=n := by simpa using len
            change Model (t.basis.map shiftRow) (b::a) ↔ Model rs (b::a)
            exact (shifted_model _ _ _).trans ((q.2 a al).trans (reduce_none_exact (no_pivot ep)))
    | some z =>
      rw [ep] at rb
      simp only [ep] at e
      cases et : buildPlan n (reduce rs (some z)) with
      | none => simp [et] at e
      | some t =>
        simp only [et,Option.map_some,Option.some.injEq] at e
        subst p
        have q := ih rb et
        have rz := selected ep
        constructor
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact h _ rz.1
          · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
            have le := q.1 s hs
            simp [shiftRow]
            omega
        · intro a len
          cases a with
          | nil => simp at len
          | cons b a =>
            have al : a.length=n := by simpa using len
            change Model (z::t.basis.map shiftRow) (b::a) ↔ Model rs (b::a)
            rw [model_cons,shifted_model,q.2 a al]
            constructor
            · rintro ⟨hz,m⟩
              exact (reduce_some_exact rz.2 hz).mp m
            · intro m
              have hz := m z rz.1
              exact ⟨hz,(reduce_some_exact rz.2 hz).mpr m⟩

structure Space where
  key : Key
  basis : System
  deriving Repr

def normalizeSpace (n : Nat) (rs : System) : Option Space :=
  (buildPlan n rs).map fun p => ⟨signature p,p.basis⟩

def Space.Valid (n : Nat) (s : Space) : Prop :=
  Bounded n s.basis ∧ canonical n s.basis=some s.key

theorem normalize_space_valid {n : Nat} {rs : System} {s : Space}
    (h : Bounded n rs) (e : normalizeSpace n rs=some s) :
    s.Valid n ∧ Equiv n s.basis rs ∧ s.basis.length+s.key.free=n := by
  unfold normalizeSpace at e
  cases ep : buildPlan n rs with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    subst s
    have q := basis_exact h ep
    have can := (canonical_iff q.1 h).mpr q.2
    simp only [canonical,ep,Option.map_some] at can
    exact ⟨⟨q.1,can⟩,q.2,p.basis_count.trans (plan_sound h ep).1⟩

theorem normalize_space_none {n : Nat} {rs : System}
    (h : Bounded n rs) (e : normalizeSpace n rs=none) :
    ∀ a : Bits,a.length=n → ¬ Model rs a := by
  unfold normalizeSpace at e
  cases ep : buildPlan n rs with
  | none =>
    intro a len m
    exact plan_inconsistent h len m ep
  | some p => simp [ep] at e

theorem valid_same {n : Nat} {s t : Space} (hs : s.Valid n) (ht : t.Valid n)
    (e : s.key=t.key) : Equiv n s.basis t.basis := by
  apply (canonical_iff hs.1 ht.1).mp
  rw [hs.2,ht.2,e]

theorem space_model_count {n : Nat} {s : Space} (h : s.Valid n) :
    modelCount n s.basis=2^s.key.free := by
  unfold modelCount
  have e := h.2
  unfold canonical at e
  cases ep : buildPlan n s.basis with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    have eq := congrArg Key.free e
    exact congrArg (fun k => 2^k) eq

end PvsNP.CNF.Affine
