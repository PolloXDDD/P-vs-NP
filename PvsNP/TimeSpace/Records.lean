import PvsNP.CNFBound.Growth

/-!
A family with k payload bits at each of 2^k addresses. A key is
tested by CNFBound.pattern on the low k variables. Two high-index
selector variables per payload position will witness disagreement.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF CNFBound Clauses CircuitCNF Lookup

abbrev Table := List Bits
def family (k : Nat) := CNFBound.tables k (2^k)
def records (k : Nat) (xs : Table) : List (Bits × Bits) := (vectors k).zip xs

theorem record_shape {k : Nat} {xs : Table} {key word : Bits}
    (hx : xs ∈ family k) (mem : (key,word) ∈ records k xs) :
    key.length = k ∧ word.length = k := by
  obtain ⟨a,b⟩ := List.of_mem_zip mem
  exact ⟨(mem_vectors _ _).mp a,(table_shape hx).2 _ b⟩

theorem record_at {k : Nat} {xs : Table} (hx : xs ∈ family k)
    {key : Bits} (len : key.length = k) : ∃ w, (key,w) ∈ records k xs := by
  have full : (records k xs).map Prod.fst = vectors k :=
    List.map_fst_zip (by rw [vectors_length,(table_shape hx).1]; exact Nat.le_refl _)
  have h := (mem_vectors _ _).mpr len
  rw [←full] at h
  obtain ⟨⟨_,w⟩,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨w,mem⟩

theorem zip_functional {ks xs : Table} {key v w : Bits} (nd : ks.Nodup)
    (hv : (key,v) ∈ ks.zip xs) (hw : (key,w) ∈ ks.zip xs) : v = w := by
  induction ks generalizing xs with
  | nil => simp at hv
  | cons k ks ih =>
    cases xs with
    | nil => simp at hv
    | cons x xs =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      by_cases h : key = k
      · have absent (u : Bits) : (key,u) ∉ ks.zip xs :=
          fun e => no (h ▸ (List.of_mem_zip e).1)
        simp [absent] at hv hw
        exact hv.2.trans hw.2.symm
      · simp [h] at hv hw
        exact ih tail hv hw

def bit (w : Bits) (i : Nat) : Bool := w[i]?.getD false

theorem bit_diff {v w : Bits} {k : Nat} (hv : v.length = k) (hw : w.length = k)
    (ne : v ≠ w) : ∃ i < k, bit v i ≠ bit w i := by
  apply Classical.byContradiction
  intro bad
  apply ne
  apply List.ext_getElem (hv.trans hw.symm)
  intro i hi hj
  have e : bit v i = bit w i :=
    Classical.byContradiction (fun h => bad ⟨i,by omega,h⟩)
  simpa [bit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using e

theorem disagreement {k : Nat} {xs ys : Table} (hx : xs ∈ family k) (hy : ys ∈ family k)
    (ne : xs ≠ ys) :
    ∃ key v w, (key,v) ∈ records k xs ∧ (key,w) ∈ records k ys ∧
      ∃ i < k, bit v i ≠ bit w i := by
  have lx := (table_shape hx).1
  have ly := (table_shape hy).1
  apply Classical.byContradiction
  intro bad
  apply ne
  apply List.ext_getElem (lx.trans ly.symm)
  intro i hi hj
  have ik : i < (vectors k).length := by rw [vectors_length]; omega
  have x : ((vectors k)[i],xs[i]) ∈ records k xs := by
    have h : i < ((vectors k).zip xs).length := by rw [List.length_zip]; omega
    have m := List.getElem_mem h
    rw [List.getElem_zip] at m
    exact m
  have y : ((vectors k)[i],ys[i]) ∈ records k ys := by
    have h : i < ((vectors k).zip ys).length := by rw [List.length_zip]; omega
    have m := List.getElem_mem h
    rw [List.getElem_zip] at m
    exact m
  exact Classical.byContradiction fun h => bad ⟨_,_,_,x,y,
    bit_diff ((table_shape hx).2 _ (List.getElem_mem hi))
      ((table_shape hy).2 _ (List.getElem_mem hj)) h⟩

theorem key_exists (a : Assignment) (k : Nat) :
    ∃ key : Bits, key.length = k ∧ All a (pattern key) := by
  induction k with
  | zero => exact ⟨[],rfl,by simp [All,pattern]⟩
  | succ k ih =>
    obtain ⟨w,len,h⟩ := ih
    refine ⟨a k :: w,by simp [len],fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with e | e
    · subst l; simp [Holds,len]
    · exact h l e

end PvsNP.TimeSpace
