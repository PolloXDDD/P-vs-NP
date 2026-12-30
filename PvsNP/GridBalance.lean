import PvsNP.GraphDegree

/-! Balanced two-colorings of a square grid have many crossing lines.
The proof requires no expansion theorem: either many rows are mixed,
or a constant true row and a constant false row force every column
to be mixed. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Grid

def cell (n r c : Nat) : Nat := n*r+c

def colorAt (n : Nat) (a : Nat → Bool) (vertical : Bool) (r c : Nat) : Bool :=
  a (if vertical then cell n c r else cell n r c)

def lineMixed (n : Nat) (f : Nat → Nat → Bool) (r : Nat) : Bool :=
  (List.range n).any (f r) && (List.range n).any (fun c => !(f r c))

def mixedLines (n : Nat) (f : Nat → Nat → Bool) : List Nat :=
  (List.range n).filter (lineMixed n f)

theorem mixed_exact (n : Nat) (f : Nat → Nat → Bool) (r : Nat) :
    lineMixed n f r=true ↔
      (∃ c<n, f r c=true) ∧ (∃ c<n, f r c=false) := by
  simp [lineMixed,List.any_eq_true]

def coloredCount (n : Nat) (f : Nat → Nat → Bool) : Nat :=
  ((List.range n).flatMap fun r => (List.range n).filter (f r)).length

def Balanced (n : Nat) (a : Nat → Bool) : Prop :=
  n*n≤4*coloredCount n (colorAt n a false) ∧
    n*n≤4*coloredCount n (fun r c => !(colorAt n a false r c))

theorem count_only_mixed (n : Nat) (f : Nat → Nat → Bool)
    (noFull : ∀ r<n, ∃ c<n, f r c=false) :
    coloredCount n f≤n*(mixedLines n f).length := by
  have h (rs : List Nat) (valid : ∀ r∈rs, r<n) :
      (rs.flatMap fun r => (List.range n).filter (f r)).length≤
        n*(rs.filter (lineMixed n f)).length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have head := noFull r (valid r (by simp))
      have tail := ih (fun q h => valid q (by simp [h]))
      cases hm : lineMixed n f r
      · have empty : (List.range n).filter (f r)=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro c hc
          obtain ⟨lt,yes⟩ := List.mem_filter.mp hc
          have mixed := (mixed_exact n f r).mpr
            ⟨⟨c,List.mem_range.mp lt,yes⟩,head⟩
          rw [hm] at mixed
          contradiction
        rw [List.flatMap_cons,List.filter_cons,empty]
        simpa only [List.length_append,List.length_nil,Nat.zero_add,hm,Bool.false_eq_true,ite_false] using tail
      · have headBound : ((List.range n).filter (f r)).length≤n := by
          simpa using List.length_filter_le (f r) (List.range n)
        rw [List.flatMap_cons,List.filter_cons]
        simp only [hm,ite_true,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
  exact h _ (fun _ h => List.mem_range.mp h)

theorem mixed_negate (n : Nat) (f : Nat → Nat → Bool) (r : Nat) :
    lineMixed n (fun r c => !(f r c)) r=lineMixed n f r := by
  apply Bool.eq_iff_iff.mpr
  rw [mixed_exact,mixed_exact]
  simp [and_comm]

theorem mixedLines_negate (n : Nat) (f : Nat → Nat → Bool) :
    mixedLines n (fun r c => !(f r c))=mixedLines n f := by
  unfold mixedLines
  congr 1
  funext r
  exact mixed_negate n f r

theorem columns_mixed {n : Nat} {a : Nat → Bool}
    (allTrue : ∃ r<n, ∀ c<n, colorAt n a false r c=true)
    (allFalse : ∃ r<n, ∀ c<n, colorAt n a false r c=false) :
    mixedLines n (colorAt n a true)=List.range n := by
  apply List.filter_eq_self.mpr
  intro c hc
  obtain ⟨r,hr,yes⟩ := allTrue
  obtain ⟨s,hs,no⟩ := allFalse
  exact (mixed_exact n _ c).mpr
    ⟨⟨r,hr,yes c (List.mem_range.mp hc)⟩,
      ⟨s,hs,no c (List.mem_range.mp hc)⟩⟩

theorem balanced_mixed_axis {n : Nat} {a : Nat → Bool} (pos : 0<n)
    (h : Balanced n a) :
    ∃ vertical : Bool, n≤4*(mixedLines n (colorAt n a vertical)).length := by
  classical
  by_cases t : ∃ r<n, ∀ c<n, colorAt n a false r c=true
  · by_cases z : ∃ r<n, ∀ c<n, colorAt n a false r c=false
    · refine ⟨true,?_⟩
      rw [columns_mixed t z,List.length_range]
      omega
    · refine ⟨false,?_⟩
      have noFull : ∀ r<n, ∃ c<n, (!(colorAt n a false r c))=false := by
        intro r hr
        apply Classical.byContradiction
        intro no
        apply z
        refine ⟨r,hr,fun c hc => ?_⟩
        cases e : colorAt n a false r c
        · rfl
        · exact False.elim (no ⟨c,hc,by simp [e]⟩)
      have b := count_only_mixed n _ noFull
      rw [mixedLines_negate] at b
      have m := Nat.mul_le_mul_left 4 b
      have q := Nat.le_trans h.2 m
      rw [←Nat.mul_assoc,Nat.mul_comm 4 n,Nat.mul_assoc] at q
      exact Nat.le_of_mul_le_mul_left q pos
  · refine ⟨false,?_⟩
    have noFull : ∀ r<n, ∃ c<n, colorAt n a false r c=false := by
      intro r hr
      apply Classical.byContradiction
      intro no
      apply t
      refine ⟨r,hr,fun c hc => ?_⟩
      cases e : colorAt n a false r c
      · exact False.elim (no ⟨c,hc,e⟩)
      · rfl
    have b := count_only_mixed n _ noFull
    have m := Nat.mul_le_mul_left 4 b
    have q := Nat.le_trans h.1 m
    rw [←Nat.mul_assoc,Nat.mul_comm 4 n,Nat.mul_assoc] at q
    exact Nat.le_of_mul_le_mul_left q pos

/-- If neighboring samples agree everywhere, every sample agrees
with the first. This implies that each mixed line contains a
crossing between consecutive vertices. -/
theorem constant_on_range (f : Nat → Bool) (n : Nat)
    (h : ∀ j, j+1<n → f j=f (j+1)) :
    ∀ j<n, f j=f 0 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro lt
    exact (h j lt).symm.trans (ih (by omega))

theorem mixed_crossing {n : Nat} {f : Nat → Nat → Bool} {r : Nat}
    (m : lineMixed n f r=true) :
    ∃ c, c+1<n ∧ f r c≠f r (c+1) := by
  apply Classical.byContradiction
  intro no
  have all : ∀ j, j+1<n → f r j=f r (j+1) := by
    intro j hj
    apply Classical.byContradiction
    intro ne
    exact no ⟨j,hj,ne⟩
  obtain ⟨⟨i,hi,yes⟩,⟨j,hj,zero⟩⟩ := (mixed_exact n f r).mp m
  have eq := (constant_on_range (f r) n all i hi).trans
    (constant_on_range (f r) n all j hj).symm
  rw [yes,zero] at eq
  contradiction

/-- Either even-indexed or odd-indexed mixed lines constitute at least
half the mixed lines. Distinct lines of the same parity never touch. -/
def parityLines (rs : List Nat) (p : Bool) : List Nat :=
  rs.filter fun i => (i%2==0)==p

theorem large_parity (rs : List Nat) :
    ∃ p : Bool, rs.length≤2*(parityLines rs p).length := by
  have q := partition_length (fun i : Nat => i%2==0) rs
  have t : parityLines rs true=rs.filter (fun i => i%2==0) := by simp [parityLines]
  have f : parityLines rs false=rs.filter (fun i => !(i%2==0)) := by
    unfold parityLines
    congr 1
    funext i
    cases i%2==0 <;> rfl
  by_cases h : (parityLines rs true).length≥(parityLines rs false).length
  · exact ⟨true,by rw [t] at h ⊢; rw [f] at h; omega⟩
  · exact ⟨false,by rw [t,f] at h; rw [f]; omega⟩

end PvsNP.CNF.DecisionDiagram.Grid
