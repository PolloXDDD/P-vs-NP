import PvsNP.CutCapacity.Size

/-!
Matching orders of growth for the number of distinguishable
prefixes. The upper bound allows arbitrary-length suffixes. The
lower bound uses one cut, a common final length, and canonical
inputs. All statements concern the actual unary-return language.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF TimeSpace

def Distinguished (x y : Bits) : Prop :=
  ∃ z : Bits, ¬ (LanguageOfCNF (x ++ z) ↔ LanguageOfCNF (y ++ z))

/-- Any family whose members require different answers on some
    shared continuation uses at most 512 n / log₂ n bits of index. -/
theorem upper {I : Type} {n b : Nat} (is : List I) (nd : is.Nodup)
    (left : I → Bits) (length : ∀ i ∈ is, (left i).length ≤ n)
    (different : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → Distinguished (left i) (left j))
    (size : 2^b ≤ is.length) : b*n.log2 ≤ 512*n := by
  obtain ⟨d,f,budget,cost,read⟩ := descriptions n
  have inj : ∀ i ∈ is, ∀ j ∈ is, f (left i) = f (left j) → i = j := by
    intro i hi j hj eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,apart⟩ := different i hi j hj ne
    exact apart (read _ _ (length i hi) (length j hj) eq z)
  have count := Cumulative.short_count is nd (fun i => f (left i)) inj d
    (fun i hi => cost _ (length i hi))
  have le : b ≤ d := Nat.le_of_not_gt fun gt =>
    Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) gt) (Nat.le_trans size count)
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) budget

/-- The two orientations of crossed pairs are allowed to differ.
    A common middle can be included in every right block. -/
theorem fooling_limit {I : Type} {n b : Nat} (is : List I) (nd : is.Nodup)
    (left right : I → Bits) (length : ∀ i ∈ is, (left i).length ≤ n)
    (label : Prop) (diag : ∀ i ∈ is, LanguageOfCNF (left i ++ right i) ↔ label)
    (cross : ∀ i ∈ is, ∀ j ∈ is, i ≠ j →
      (LanguageOfCNF (left i ++ right j) ↔ ¬label) ∨
      (LanguageOfCNF (left j ++ right i) ↔ ¬label))
    (size : 2^b ≤ is.length) : b*n.log2 ≤ 512*n := by
  refine upper is nd left length ?_ size
  intro i hi j hj ne
  rcases cross i hi j hj ne with bad | bad
  · refine ⟨right j,?_⟩
    rw [bad,diag j hj]
    by_cases h : label <;> simp [h]
  · refine ⟨right i,?_⟩
    rw [bad,diag i hi]
    by_cases h : label <;> simp [h]

noncomputable def first (k : Nat) (xs : Table) := formulaCode (side k false xs)
noncomputable def last (k n : Nat) (ys : Table) :=
  formulaCode (center k n) ++ formulaCode (side k true ys)

theorem mixed {n k : Nat} {xs ys : Table} (hx : xs ∈ family k) (hy : ys ∈ family k) :
    LanguageOfCNF (first k xs ++ last k n ys) ↔ xs ≠ ys := by
  rw [←instance_correct n hx hy,instance_code,List.append_assoc]
  rfl

/-- A lower bound with every comparison made at the same cut of
    a well-formed word of the specified total length. -/
def Attained (n b : Nat) : Prop :=
  ∃ (p : Nat) (xs : List Bits), p ≤ n ∧ xs.Nodup ∧ xs.length = 2^b ∧
    (∀ x ∈ xs, x.length = p) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ z : Bits, p+z.length = n ∧
      (∃ f : Formula, x ++ z = formulaCode f ∧ ¬ Satisfiable f) ∧
      (∃ g : Formula, y ++ z = formulaCode g ∧ Satisfiable g)

theorem lower {n k : Nat} (scale : Scale n k) : Attained n (payload k) := by
  have len : ∀ xs ∈ family k, (first k xs).length = chunk k :=
    fun _ h => side_length scale.large false h
  have uniq : ((family k).map (first k)).Nodup := by
    apply Lookup.map_unique (CNFBound.table_unique ..)
    intro xs hx ys hy eq
    apply Classical.byContradiction
    intro ne
    have yes := (mixed (n := n) hx hy).mpr ne
    rw [eq] at yes
    exact (mixed hy hy).mp yes rfl
  refine ⟨chunk k,_,by have := scale.lo; omega,uniq,?_,?_,?_⟩
  · rw [List.length_map,family,CNFBound.table_count]
    rfl
  · intro x hx
    obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hx
    exact len xs h
  · intro x hx y hy ne
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hy
    have code (zs : Table) : first k zs ++ last k n xs = formulaCode (instanceCNF k n zs xs) := by
      rw [instance_code,List.append_assoc]; rfl
    refine ⟨last k n xs,?_,⟨_,code xs,fun h => (instance_sat n hxs hxs).mp h rfl⟩,
      ⟨_,code ys,(instance_sat n hys hxs).mpr (fun e => ne (congrArg (first k) e.symm))⟩⟩
    rw [←len xs hxs,←List.length_append,code,instance_length scale hxs hxs]

theorem Attained.bound {n b : Nat} (h : Attained n b) : b*n.log2 ≤ 512*n := by
  obtain ⟨p,xs,small,nd,size,len,diff⟩ := h
  refine upper xs nd id (fun x hx => Nat.le_trans (Nat.le_of_eq (len x hx)) small) ?_ (Nat.le_of_eq size.symm)
  intro x hx y hy ne
  obtain ⟨z,_,⟨f,fx,no⟩,⟨g,gy,yes⟩⟩ := diff x hx y hy ne
  refine ⟨z,?_⟩
  simp only [id,fx,gy,language_iff_sat,no,yes]
  decide

/-- The existing packed family has the optimal order of payload
    for a single cut, up to absolute constants. -/
theorem sharp (n : Nat) (large : threshold ≤ n) :
    (∃ b, Attained n b ∧ n ≤ 192*b*n.log2) ∧
    (∀ b, Attained n b → b*n.log2 ≤ 512*n) := by
  obtain ⟨k,scale⟩ := choose_scale n large
  refine ⟨⟨payload k,lower scale,?_⟩,fun _ h => h.bound⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans scale.bounds.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ scale.bounds.1))

end PvsNP.CutCapacity
