import PvsNP.TimeSpace.Records

/-!
Each record costs just one clause. The selector variables name a
position and a Boolean value. A common family of binary clauses
makes distinct selector choices incompatible across the two halves.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF CNFBound Clauses CircuitCNF Lookup

def selector (k i : Nat) (b : Bool) := k + 2*i + b.toNat

theorem selector_range {k i : Nat} (h : i < k) (b : Bool) :
    k ≤ selector k i b ∧ selector k i b < 3*k := by
  cases b <;> simp [selector] <;> omega

theorem selector_inj {k i j : Nat} {a b : Bool}
    (h : selector k i a = selector k j b) : i = j ∧ a = b := by
  cases a <;> cases b <;> simp [selector] at h ⊢ <;> omega

def gates (k : Nat) : List Nat := List.range' k (2*k)

theorem mem_gates {k i : Nat} : i ∈ gates k ↔ k ≤ i ∧ i < 3*k := by
  simp only [gates,List.mem_range'_1]
  omega

def banPair (i j : Nat) : Formula :=
  forbid [⟨i,true⟩,⟨j,decide (i ≠ j)⟩]

def exclusive (k : Nat) : Formula :=
  (gates k).flatMap fun i => (gates k).flatMap (banPair i)

def Single (a : Assignment) (k : Nat) : Prop :=
  ∀ i ∈ gates k, ∀ j ∈ gates k, a i = true → a j = true → i = j

theorem exclusive_iff (a : Assignment) (k : Nat) :
    Model a (exclusive k) ↔ Single a k := by
  simp only [exclusive,model_flatMap,banPair,forbid_correct]
  constructor
  · intro h i hi j hj u v
    apply Classical.byContradiction
    intro ne
    apply h i hi j hj
    simp [All,Holds,u,v,ne]
  · intro h i hi j hj all
    have u : a i = true := all _ List.mem_cons_self
    have v : a j = decide (i ≠ j) := all ⟨j,decide (i ≠ j)⟩ (by simp)
    by_cases e : i = j
    · subst j; simp [u] at v
    · exact e (h i hi j hj u (by simpa [e] using v))

def label (k : Nat) (flip : Bool) (w : Bits) (i : Nat) : Nat :=
  selector k i (bit w i ^^ flip)

def misses (k : Nat) (flip : Bool) (w : Bits) : Clause :=
  (List.range k).map fun i => ⟨label k flip w i,false⟩

def row (k : Nat) (flip : Bool) (r : Bits × Bits) : Formula :=
  forbid (pattern r.1 ++ misses k flip r.2)

def half (k : Nat) (flip : Bool) (xs : Table) : Formula :=
  (records k xs).flatMap (row k flip)

theorem row_iff (a : Assignment) (k : Nat) (flip : Bool) (key w : Bits) :
    Model a (row k flip (key,w)) ↔
      (All a (pattern key) → ∃ i < k, a (label k flip w i) = true) := by
  rw [row,forbid_correct,all_append]
  constructor
  · intro h keyOK
    apply Classical.byContradiction
    intro absent
    apply h
    refine ⟨keyOK,fun l hl => ?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    show a (label k flip w i) = false
    cases e : a (label k flip w i) with
    | false => rfl
    | true => exact False.elim (absent ⟨i,List.mem_range.mp hi,e⟩)
  · rintro h ⟨keyOK,all⟩
    obtain ⟨i,hi,active⟩ := h keyOK
    have no : a (label k flip w i) = false :=
      all _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    exact Bool.false_ne_true (no.symm.trans active)

theorem half_iff (a : Assignment) (k : Nat) (flip : Bool) (xs : Table) :
    Model a (half k flip xs) ↔
      ∀ key w, (key,w) ∈ records k xs → All a (pattern key) →
        ∃ i < k, a (label k flip w i) = true := by
  rw [half,model_flatMap]
  constructor
  · intro h key w mem
    exact (row_iff ..).mp (h _ mem)
  · rintro h ⟨key,w⟩ mem
    exact (row_iff ..).mpr (h _ _ mem)

theorem chosen_row {k i : Nat} {a : Assignment} {flip : Bool}
    {xs : Table} {key w : Bits} (hx : xs ∈ family k)
    (mem : (key,w) ∈ records k xs) (keyOK : All a (pattern key))
    (hi : i < k) (active : a (label k flip w i) = true) :
    Model a (half k flip xs) := by
  apply (half_iff ..).mpr
  intro k' w' h' valid
  have eq := pattern_unique a
    ((record_shape hx h').1.trans (record_shape hx mem).1.symm) valid keyOK
  subst k'
  have e : w' = w := zip_functional (vectors_nodup k) h' mem
  subst w'
  exact ⟨i,hi,active⟩

theorem witness {k i : Nat} {key v w : Bits} (len : key.length = k)
    (hi : i < k) (ne : bit v i ≠ bit w i) :
    ∃ a : Assignment, All a (pattern key) ∧ Model a (exclusive k) ∧
      a (label k false v i) = true ∧ a (label k true w i) = true := by
  obtain ⟨base,hbase⟩ := pattern_model key
  let chosen := label k false v i
  let a := fun j => if j < k then base j else decide (j = chosen)
  have big : k ≤ chosen := (selector_range hi _).1
  have active : a chosen = true := by simp [a,Nat.not_lt.mpr big]
  have eq : label k true w i = chosen := by
    unfold chosen label
    cases e : bit v i <;> cases f : bit w i <;> simp [e,f] at ne ⊢
  refine ⟨a,?_,(exclusive_iff a k).mpr ?_,active,eq.symm ▸ active⟩
  · intro l hl
    have b := (pattern_read key l hl).1
    simpa [Holds,a,show l.index < k by omega] using hbase _ hl
  · intro x hx y hy yes yes'
    have lx := (mem_gates.mp hx).1
    have ly := (mem_gates.mp hy).1
    simp [a,Nat.not_lt.mpr lx,Nat.not_lt.mpr ly] at yes yes'
    exact yes.trans yes'.symm

/-- Two equal records request incompatible selectors at their common
    address. A different bit gives a witness for both requested signs. -/
theorem pair_sat {k : Nat} {xs ys : Table} (hx : xs ∈ family k) (hy : ys ∈ family k) :
    Satisfiable (half k false xs ++ exclusive k ++ half k true ys) ↔ xs ≠ ys := by
  constructor
  · rintro ⟨a,h⟩ rfl
    change Model a (half k false xs ++ exclusive k ++ half k true xs) at h
    rw [model_append,model_append,exclusive_iff,half_iff,half_iff] at h
    obtain ⟨key,len,valid⟩ := key_exists a k
    obtain ⟨w,mem⟩ := record_at hx len
    obtain ⟨i,hi,x⟩ := h.1.1 key w mem valid
    obtain ⟨j,hj,y⟩ := h.2 key w mem valid
    have e := h.1.2 _ (mem_gates.mpr (selector_range hi _))
      _ (mem_gates.mpr (selector_range hj _)) x y
    obtain ⟨rfl,bad⟩ := selector_inj e
    cases e : bit w i <;> simp [e] at bad
  · intro ne
    obtain ⟨key,v,w,x,y,i,hi,diff⟩ := disagreement hx hy ne
    obtain ⟨a,valid,single,l,r⟩ := witness (record_shape hx x).1 hi diff
    exact ⟨a,(model_append ..).mpr ⟨(model_append ..).mpr
      ⟨chosen_row hx x valid hi l,single⟩,chosen_row hy y valid hi r⟩⟩

end PvsNP.TimeSpace
