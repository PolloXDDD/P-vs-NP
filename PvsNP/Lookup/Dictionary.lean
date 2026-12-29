import PvsNP.Lookup.Verifier

/-! Corrección del verificador en entradas codificadas. La especificación
    es pertenencia ordinaria a una lista de palabras binarias. -/

set_option autoImplicit false
namespace PvsNP.Lookup
open Phase

def dataBits : Bits → Bits
  | [] => []
  | b :: bs => false :: b :: dataBits bs

def database : List Bits → Bits
  | [] => []
  | x :: xs => true :: false :: (dataBits x ++ database xs)

def query (y : Bits) : Bits := true :: true :: y.reverse

@[simp] theorem length_dataBits (x : Bits) : (dataBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [dataBits, ih, Nat.mul_succ]

@[simp] theorem length_query (y : Bits) : (query y).length = y.length + 2 := by
  simp [query]

theorem scan_check (ys w stack : Bits) :
    scan checkBits w stack ys = true ↔ stack = ys := by
  induction ys generalizing stack with
  | nil => cases stack <;> simp [scan, finish]
  | cons b bs ih =>
    cases stack with
    | nil => simp [scan, command]
    | cons a as =>
      by_cases h : a = b
      · subst a
        simpa [scan, command, restCert] using ih as
      · simp [scan, command, h]

theorem scan_skip (r zs w stack : Bits) :
    scan seek w stack (dataBits r ++ zs) = scan seek w stack zs := by
  induction r with
  | nil => rfl
  | cons a r ih => exact ih

theorem scan_locked (r zs w stack : Bits) :
    scan locked w stack (dataBits r ++ zs) = scan locked w stack zs := by
  induction r with
  | nil => rfl
  | cons a r ih => exact ih

theorem scan_save (r zs w stack : Bits) :
    scan save w stack (dataBits r ++ zs) = scan save w (r.reverse ++ stack) zs := by
  induction r generalizing stack with
  | nil => rfl
  | cons a r ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact ih (a :: stack)

theorem scan_rest (rows : List Bits) (y w stack : Bits) :
    scan locked w stack (database rows ++ query y) = scan checkBits w stack y.reverse := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change scan locked w stack ((dataBits r ++ database rows) ++ query y) = _
    rw [List.append_assoc, scan_locked, ih]

theorem scan_selected (rows : List Bits) (y w stack : Bits) :
    scan save w stack (database rows ++ query y) = scan checkBits w stack y.reverse := by
  cases rows with
  | nil => rfl
  | cons r rows =>
    change scan locked w stack ((dataBits r ++ database rows) ++ query y) = _
    rw [List.append_assoc, scan_locked, scan_rest]

theorem record_selected (r : Bits) (rows : List Bits) (y w : Bits) :
    scan seek (true :: w) [] (database (r :: rows) ++ query y) = true ↔ r = y := by
  change scan save w [] ((dataBits r ++ database rows) ++ query y) = true ↔ _
  rw [List.append_assoc, scan_save, List.append_nil, scan_selected, scan_check]
  exact ⟨fun h => by simpa using congrArg List.reverse h, congrArg List.reverse⟩

theorem record_skipped (r : Bits) (rows : List Bits) (y w : Bits)
    (h : w.head? ≠ some true) :
    scan seek w [] (database (r :: rows) ++ query y) =
      scan seek w.tail [] (database rows ++ query y) := by
  have aux (v : Bits) :
      scan seek v [] ((dataBits r ++ database rows) ++ query y) =
        scan seek v [] (database rows ++ query y) := by
    rw [List.append_assoc, scan_skip]
  cases w with
  | nil => exact aux []
  | cons b bs =>
    cases b with
    | false => exact aux bs
    | true => exact (h rfl).elim

theorem scan_dictionary (rows : List Bits) (y : Bits) :
    (∃ w : Bits, scan seek w [] (database rows ++ query y) = true) ↔ y ∈ rows := by
  induction rows with
  | nil =>
    constructor
    · rintro ⟨w, h⟩
      exact (Bool.false_ne_true h).elim
    · intro h; cases h
  | cons r rows ih =>
    rw [List.mem_cons]
    constructor
    · rintro ⟨w, h⟩
      by_cases hw : w.head? = some true
      · cases w with
        | nil => cases hw
        | cons b bs =>
          have e : b = true := Option.some.inj hw
          subst b
          exact Or.inl ((record_selected r rows y bs).mp h).symm
      · rw [record_skipped r rows y w hw] at h
        exact Or.inr (ih.mp ⟨_, h⟩)
    · rintro (e | h)
      · exact ⟨[true], (record_selected r rows y []).mpr e.symm⟩
      · obtain ⟨w, hw⟩ := ih.mpr h
        exact ⟨false :: w, (record_skipped _ _ _ _ (by simp)).trans hw⟩

theorem language_iff_scan (x : Bits) :
    language x ↔ ∃ w : Bits, scan seek w [] x = true := by
  constructor
  · rintro ⟨w, _, yes⟩; exact ⟨w, yes⟩
  · rintro ⟨w, yes⟩
    exact ⟨w.take x.length, by simp [Nat.min_le_left],
      (scan_take x seek w [] _ (Nat.le_refl _)).trans yes⟩

theorem membership (rows : List Bits) (y : Bits) :
    language (database rows ++ query y) ↔ y ∈ rows :=
  (language_iff_scan _).trans (scan_dictionary rows y)

end PvsNP.Lookup
