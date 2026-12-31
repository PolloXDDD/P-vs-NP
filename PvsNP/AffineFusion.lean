import PvsNP.AffineDimension

/-! Combine distinct affine indicators using certified partitions.
Equal-weight sibling spaces merge into their parent; a parent
and opposite-weight child cancel into the complementary coset. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def fuse (n : Nat) (t u : Entry) : Option Entry :=
  if t.2=u.2 then (join n t.1 u.1).map fun p => (p,t.2)
  else if t.2= -u.2 then
    match difference n t.1 u.1 with
    | some s => some (s,t.2)
    | none => (difference n u.1 t.1).map fun s => (s,u.2)
  else none

theorem fuse_valid {n : Nat} {t u v : Entry}
    (ht : t.1.Valid n) (hu : u.1.Valid n) (h : fuse n t u=some v) :
    v.1.Valid n := by
  unfold fuse at h
  split at h
  · cases e : join n t.1 u.1
    · simp [e] at h
    · simp only [e,Option.map_some,Option.some.injEq] at h
      subst v
      exact join_valid ht e
  · split at h
    · cases e : difference n t.1 u.1
      · simp only [e] at h
        cases e' : difference n u.1 t.1
        · simp [e'] at h
        · simp only [e',Option.map_some,Option.some.injEq] at h
          subst v
          exact difference_valid hu ht e'
      · simp only [e,Option.some.injEq] at h
        subst v
        exact difference_valid ht hu e
    · contradiction

theorem fuse_value {n : Nat} {t u v : Entry} {a : Bits}
    (ht : t.1.Valid n) (hu : u.1.Valid n) (h : fuse n t u=some v)
    (len : a.length=n) : entryValue v a=entryValue t a+entryValue u a := by
  unfold fuse at h
  split at h
  next same =>
    cases e : join n t.1 u.1
    · simp [e] at h
    · next p =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst v
      have ev := join_partition ht hu e len
      unfold entryValue
      change t.2*indicator (systemTest p.basis a)=t.2*indicator (systemTest t.1.basis a)+u.2*indicator (systemTest u.1.basis a)
      rw [←same,←Int.mul_add,ev]
  next ne =>
    split at h
    next opp =>
      cases e : difference n t.1 u.1
      · simp only [e] at h
        cases e' : difference n u.1 t.1
        · simp [e'] at h
        · next p =>
          simp only [e',Option.map_some,Option.some.injEq] at h
          subst v
          have ev := difference_partition hu ht e' len
          unfold entryValue
          change u.2*indicator (systemTest p.basis a)=t.2*indicator (systemTest t.1.basis a)+u.2*indicator (systemTest u.1.basis a)
          rw [opp,ev,Int.mul_add,Int.neg_mul]
          omega
      · next p =>
        simp only [e,Option.some.injEq] at h
        subst v
        have ev := difference_partition ht hu e len
        unfold entryValue
        change t.2*indicator (systemTest p.basis a)=t.2*indicator (systemTest t.1.basis a)+u.2*indicator (systemTest u.1.basis a)
        rw [ev,Int.mul_add,opp,Int.neg_mul]
        rw [Int.neg_mul]
        omega
    next => contradiction

theorem fuse_mass {n : Nat} {t u v : Entry} (h : fuse n t u=some v) :
    v.2.natAbs≤t.2.natAbs+u.2.natAbs := by
  unfold fuse at h
  split at h
  · cases e : join n t.1 u.1
    · simp [e] at h
    · simp only [e,Option.map_some,Option.some.injEq] at h
      subst v
      simp
  · split at h
    · cases e : difference n t.1 u.1
      · simp only [e] at h
        cases e' : difference n u.1 t.1
        · simp [e'] at h
        · simp only [e',Option.map_some,Option.some.injEq] at h
          subst v
          simp
      · simp only [e,Option.some.injEq] at h
        subst v
        simp
    · contradiction

def pullFuse (n : Nat) (t : Entry) : State → Option (Entry × State)
  | [] => none
  | u::us =>
    match fuse n t u with
    | some v => some (v,us)
    | none => (pullFuse n t us).map fun (v,tail) => (v,u::tail)

theorem pull_valid {n : Nat} {t v : Entry} {s tail : State}
    (ht : t.1.Valid n) (hs : Valid n s) (h : pullFuse n t s=some (v,tail)) :
    v.1.Valid n ∧ Valid n tail := by
  induction s generalizing v tail with
  | nil => contradiction
  | cons u us ih =>
    have hu := hs u (by simp)
    have htail : Valid n us := fun x hx => hs x (by simp [hx])
    unfold pullFuse at h
    cases e : fuse n t u with
    | some w =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨fuse_valid ht hu e,htail⟩
    | none =>
      cases er : pullFuse n t us with
      | none => simp [e,er] at h
      | some z =>
        obtain ⟨w,r⟩ := z
        simp only [e,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have q := ih htail er
        refine ⟨q.1,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact q.2 x hx

theorem pull_value {n : Nat} {t v : Entry} {s tail : State} {a : Bits}
    (ht : t.1.Valid n) (hs : Valid n s) (h : pullFuse n t s=some (v,tail))
    (len : a.length=n) :
    entryValue v a+value tail a=entryValue t a+value s a := by
  induction s generalizing v tail with
  | nil => contradiction
  | cons u us ih =>
    have hu := hs u (by simp)
    have htail : Valid n us := fun x hx => hs x (by simp [hx])
    unfold pullFuse at h
    cases e : fuse n t u with
    | some w =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [fuse_value ht hu e len,value]
      omega
    | none =>
      cases er : pullFuse n t us with
      | none => simp [e,er] at h
      | some z =>
        obtain ⟨w,r⟩ := z
        simp only [e,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have q := ih htail er
        simp only [value]
        omega

theorem pull_length {n : Nat} {t v : Entry} {s tail : State}
    (h : pullFuse n t s=some (v,tail)) : tail.length+1=s.length := by
  induction s generalizing v tail with
  | nil => contradiction
  | cons u us ih =>
    unfold pullFuse at h
    cases e : fuse n t u with
    | some w =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | none =>
      cases er : pullFuse n t us with
      | none => simp [e,er] at h
      | some z =>
        obtain ⟨w,r⟩ := z
        simp only [e,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have q := ih er
        simp only [List.length_cons]
        omega

theorem pull_mass {n : Nat} {t v : Entry} {s tail : State}
    (h : pullFuse n t s=some (v,tail)) : v.2.natAbs+mass tail≤t.2.natAbs+mass s := by
  induction s generalizing v tail with
  | nil => contradiction
  | cons u us ih =>
    unfold pullFuse at h
    cases e : fuse n t u with
    | some w =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have q := fuse_mass e
      simp only [mass]
      omega
    | none =>
      cases er : pullFuse n t us with
      | none => simp [e,er] at h
      | some z =>
        obtain ⟨w,r⟩ := z
        simp only [e,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have q := ih er
        simp only [mass]
        omega

def fuseOnce (n : Nat) : State → Option State
  | [] => none
  | t::ts =>
    match pullFuse n t ts with
    | some (v,tail) => some (v::tail)
    | none => (fuseOnce n ts).map (t::·)

theorem fuse_once_valid {n : Nat} {s out : State} (hs : Valid n s)
    (h : fuseOnce n s=some out) : Valid n out := by
  induction s generalizing out with
  | nil => contradiction
  | cons t ts ih =>
    have ht := hs t (by simp)
    have htail : Valid n ts := fun x hx => hs x (by simp [hx])
    unfold fuseOnce at h
    cases e : pullFuse n t ts with
    | some z =>
      obtain ⟨v,tail⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      have q := pull_valid ht htail e
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact q.1
      · exact q.2 u hu
    | none =>
      cases er : fuseOnce n ts with
      | none => simp [e,er] at h
      | some tail =>
        simp only [e,er,Option.map_some,Option.some.injEq] at h
        subst out
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ht
        · exact ih htail er u hu

theorem fuse_once_value {n : Nat} {s out : State} {a : Bits}
    (hs : Valid n s) (h : fuseOnce n s=some out) (len : a.length=n) :
    value out a=value s a := by
  induction s generalizing out with
  | nil => contradiction
  | cons t ts ih =>
    have ht := hs t (by simp)
    have htail : Valid n ts := fun x hx => hs x (by simp [hx])
    unfold fuseOnce at h
    cases e : pullFuse n t ts with
    | some z =>
      obtain ⟨v,tail⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      exact pull_value ht htail e len
    | none =>
      cases er : fuseOnce n ts with
      | none => simp [e,er] at h
      | some tail =>
        simp only [e,er,Option.map_some,Option.some.injEq] at h
        subst out
        simp only [value,ih htail er]

theorem fuse_once_length {n : Nat} {s out : State} (h : fuseOnce n s=some out) :
    out.length+1=s.length := by
  induction s generalizing out with
  | nil => contradiction
  | cons t ts ih =>
    unfold fuseOnce at h
    cases e : pullFuse n t ts with
    | some z =>
      obtain ⟨v,tail⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      have q := pull_length e
      simp only [List.length_cons]
      omega
    | none =>
      cases er : fuseOnce n ts with
      | none => simp [e,er] at h
      | some tail =>
        simp only [e,er,Option.map_some,Option.some.injEq] at h
        subst out
        have q := ih er
        simp only [List.length_cons]
        omega

theorem fuse_once_mass {n : Nat} {s out : State} (h : fuseOnce n s=some out) :
    mass out≤mass s := by
  induction s generalizing out with
  | nil => contradiction
  | cons t ts ih =>
    unfold fuseOnce at h
    cases e : pullFuse n t ts with
    | some z =>
      obtain ⟨v,tail⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      exact pull_mass e
    | none =>
      cases er : fuseOnce n ts with
      | none => simp [e,er] at h
      | some tail =>
        simp only [e,er,Option.map_some,Option.some.injEq] at h
        subst out
        have q := ih er
        simp only [mass]
        omega

def fuseLoop (n : Nat) : Nat → State → State
  | 0,s => s
  | fuel+1,s =>
    match fuseOnce n s with
    | none => s
    | some t => fuseLoop n fuel (compact t)

theorem fuse_loop_valid {n : Nat} (fuel : Nat) {s : State} (h : Valid n s) :
    Valid n (fuseLoop n fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold fuseLoop
    split
    · exact h
    next t e => exact ih (compact_valid (fuse_once_valid h e))

theorem fuse_loop_value {n : Nat} (fuel : Nat) {s : State} {a : Bits}
    (h : Valid n s) (len : a.length=n) : value (fuseLoop n fuel s) a=value s a := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold fuseLoop
    split
    · rfl
    next t e =>
      have ht := fuse_once_valid h e
      exact (ih (compact_valid ht)).trans ((compact_value ht len).trans (fuse_once_value h e len))

theorem fuse_loop_length (n fuel : Nat) (s : State) : (fuseLoop n fuel s).length≤s.length := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    unfold fuseLoop
    split
    · exact Nat.le_refl _
    next t e =>
      have q := fuse_once_length e
      exact Nat.le_trans (ih _) (Nat.le_trans (compact_length _) (by omega))

theorem fuse_loop_mass (n fuel : Nat) (s : State) : mass (fuseLoop n fuel s)≤mass s := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    unfold fuseLoop
    split
    · exact Nat.le_refl _
    next t e => exact Nat.le_trans (ih _) (Nat.le_trans (compact_mass _) (fuse_once_mass e))

theorem fuse_loop_fixed (n fuel : Nat) (s : State) (h : s.length≤fuel) :
    fuseOnce n (fuseLoop n fuel s)=none := by
  induction fuel generalizing s with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp (by omega)
    subst s
    rfl
  | succ fuel ih =>
    unfold fuseLoop
    split
    next e => exact e
    next t e =>
      have q := fuse_once_length e
      have le := compact_length t
      exact ih _ (by omega)

def compress (n : Nat) (s : State) : State :=
  fuseLoop n s.length (compact s)

theorem compress_valid {n : Nat} {s : State} (h : Valid n s) : Valid n (compress n s) :=
  fuse_loop_valid _ (compact_valid h)

theorem compress_value {n : Nat} {s : State} {a : Bits}
    (h : Valid n s) (len : a.length=n) : value (compress n s) a=value s a :=
  (fuse_loop_value _ (compact_valid h) len).trans (compact_value h len)

theorem compress_length (n : Nat) (s : State) : (compress n s).length≤s.length :=
  Nat.le_trans (fuse_loop_length n _ _) (compact_length s)

theorem compress_mass (n : Nat) (s : State) : mass (compress n s)≤mass s :=
  Nat.le_trans (fuse_loop_mass n _ _) (compact_mass s)

theorem compress_fixed (n : Nat) (s : State) : fuseOnce n (compress n s)=none :=
  fuse_loop_fixed n _ _ (compact_length s)

end PvsNP.CNF.Affine.Frontier
