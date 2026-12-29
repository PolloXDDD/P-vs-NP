import PvsNP.Lookup.Dictionary
import PvsNP.Observations

/-!
Con M claves de k bits formamos 2^M diccionarios, todos de la misma longitud.
La palabra `true :: clave` está presente exactamente cuando su bit vale uno.
-/
set_option autoImplicit false
namespace PvsNP.Lookup

def vectors : Nat → List Bits
  | 0 => [[]]
  | k + 1 => (vectors k).map (false :: ·) ++ (vectors k).map (true :: ·)

theorem vectors_length (k : Nat) : (vectors k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [vectors, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_vectors (x : Bits) (k : Nat) : x ∈ vectors k ↔ x.length = k := by
  induction k generalizing x with
  | zero => simp [vectors]
  | succ k ih =>
    cases x with
    | nil => simp [vectors]
    | cons b x => cases b <;> simp [vectors, ih]

theorem map_unique {α β : Type} {f : α → β} {xs : List α} (h : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp_of_mem fun ha hb ne e => ne (inj _ ha _ hb e))

theorem vectors_nodup (k : Nat) : (vectors k).Nodup := by
  induction k with
  | zero => simp [vectors]
  | succ k ih =>
    rw [vectors]
    apply List.pairwise_append.mpr
    refine ⟨map_unique ih ?_, map_unique ih ?_, ?_⟩
    · intro a _ b _ e; exact (List.cons.inj e).2
    · intro a _ b _ e; exact (List.cons.inj e).2
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp

def rows (keys : List Bits) (flags : Bits) : List Bits :=
  List.zipWith (fun key b => b :: key) keys flags

theorem mem_rows {keys : List Bits} {flags key : Bits} {b : Bool}
    (h : b :: key ∈ rows keys flags) : key ∈ keys := by
  induction keys generalizing flags with
  | nil => simp [rows] at h
  | cons k ks ih =>
    cases flags with
    | nil => simp [rows] at h
    | cons a rest =>
      rcases List.mem_cons.mp h with e | e
      · exact List.mem_cons.mpr (.inl (List.cons.inj e).2)
      · exact List.mem_cons_of_mem _ (ih e)

theorem rows_unique (keys : List Bits) (xs ys : Bits) (nd : keys.Nodup)
    (hx : xs.length = keys.length) (hy : ys.length = keys.length)
    (same : ∀ key ∈ keys, (true :: key ∈ rows keys xs ↔ true :: key ∈ rows keys ys)) :
    xs = ys := by
  induction keys generalizing xs ys with
  | nil => simp at hx hy; exact hx.trans hy.symm
  | cons k ks ih =>
    obtain ⟨nk, nodup⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      cases ys with
      | nil => simp at hy
      | cons b ys =>
        have head := same k List.mem_cons_self
        have absent (zs : Bits) : true :: k ∉ rows ks zs := fun h => nk (mem_rows h)
        change (true :: k ∈ (a :: k) :: rows ks xs ↔
          true :: k ∈ (b :: k) :: rows ks ys) at head
        simp only [List.mem_cons, absent, or_false, List.cons.injEq, and_true] at head
        have bit : a = b := by cases a <;> cases b <;> simp at head ⊢
        subst b
        apply congrArg (List.cons a)
        apply ih _ _ nodup (Nat.succ.inj hx) (Nat.succ.inj hy)
        intro key hkey
        have ne : key ≠ k := fun h => nk (h ▸ hkey)
        have agree := same key (List.mem_cons_of_mem _ hkey)
        change (true :: key ∈ (a :: k) :: rows ks xs ↔
          true :: key ∈ (a :: k) :: rows ks ys) at agree
        simpa [ne] using agree

theorem length_rows (keys : List Bits) (xs : Bits) (k : Nat)
    (hk : ∀ key ∈ keys, key.length = k) (hx : xs.length = keys.length) :
    (database (rows keys xs)).length = (2*k + 4) * keys.length := by
  induction keys generalizing xs with
  | nil => simp [rows, database]
  | cons key keys ih =>
    cases xs with
    | nil => simp at hx
    | cons b xs =>
      change (database ((b :: key) :: rows keys xs)).length = _
      rw [database, List.length_cons, List.length_cons, List.length_append, length_dataBits,
        List.length_cons, hk key List.mem_cons_self, ih xs
          (fun y hy => hk y (List.mem_cons_of_mem _ hy)) (Nat.succ.inj hx),
        List.length_cons, Nat.mul_succ (2*k + 4) keys.length]
      omega

def dictionary (k : Nat) (xs : Bits) : Bits := database (rows (vectors k) xs)

def prefixSize (k : Nat) : Nat := (2*k + 4) * 2^k

theorem dictionary_length {k : Nat} {xs : Bits} (hx : xs.length = 2^k) :
    (dictionary k xs).length = prefixSize k := by
  rw [dictionary, length_rows _ _ k (fun key h => (mem_vectors key k).mp h)
    (by rw [vectors_length, hx]), vectors_length]
  rfl

/-- Todas las consultas tienen k+3 bits. Si dan las mismas respuestas,
    cada clave tiene el mismo bit de pertenencia. -/
theorem distinguish {k : Nat} {xs ys : Bits}
    (hx : xs.length = 2^k) (hy : ys.length = 2^k)
    (same : ∀ key ∈ vectors k,
      (language (dictionary k xs ++ query (true :: key)) ↔
       language (dictionary k ys ++ query (true :: key)))) : xs = ys := by
  apply rows_unique (vectors k) xs ys (vectors_nodup k) (by rwa [vectors_length])
    (by rwa [vectors_length])
  intro key hk
  simpa only [dictionary, membership] using same key hk

end PvsNP.Lookup
