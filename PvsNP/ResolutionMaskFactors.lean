import PvsNP.ResolutionMonomialRegistry

/-! Convert the project's actual Boolean-polynomial bit-mask supports
to ordered lists of variable indices. AND normalization of a union
of factors agrees with the Boolean quotient's support union. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open DecisionDiagram.Branching.CoverTable (union)

theorem sort_factors_mem (xs : List Nat) (a : Nat) :
    a∈sortFactors xs ↔ a∈xs := by
  induction xs with
  | nil => simp [sortFactors]
  | cons x xs ih => rw [sortFactors,insert_mem,ih,List.mem_cons]

theorem collapse_and_mem (xs : List Nat) (a : Nat) :
    a∈collapseFactors false xs ↔ a∈xs := by
  induction xs using collapseFactors.induct false with
  | case1 => simp [collapseFactors]
  | case2 x => simp [collapseFactors]
  | case3 x xs h ih => contradiction
  | case4 x xs h ih => simp [collapseFactors,ih]
  | case5 x y xs ne ih => simp [collapseFactors,ne,ih]

theorem normalize_and_mem (xs : List Nat) (a : Nat) :
    a∈normalizeFactors false xs ↔ a∈xs := by
  rw [normalizeFactors,collapse_and_mem,sort_factors_mem]

theorem strict_lists_eq {xs ys : List Nat}
    (hx : xs.Pairwise (·<·)) (hy : ys.Pairwise (·<·))
    (mem : ∀ a,a∈xs↔a∈ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have bad := (mem y).mpr (by simp)
      simp at bad
  | cons x xs ih =>
    cases ys with
    | nil =>
      have bad := (mem x).mp (by simp)
      simp at bad
    | cons y ys =>
      obtain ⟨lx,lt⟩ := List.pairwise_cons.mp hx
      obtain ⟨ry,rt⟩ := List.pairwise_cons.mp hy
      have hxy : x≤y := by
        rcases List.mem_cons.mp ((mem y).mpr (by simp)) with e|h
        · omega
        · exact Nat.le_of_lt (lx y h)
      have hyx : y≤x := by
        rcases List.mem_cons.mp ((mem x).mp (by simp)) with e|h
        · omega
        · exact Nat.le_of_lt (ry x h)
      have e : x=y := Nat.le_antisymm hxy hyx
      subst y
      congr 1
      apply ih lt rt
      intro a
      constructor
      · intro h
        rcases List.mem_cons.mp ((mem a).mp (List.mem_cons_of_mem _ h)) with e|ha
        · subst a
          exact False.elim (Nat.lt_irrefl _ (lx x h))
        · exact ha
      · intro h
        rcases List.mem_cons.mp ((mem a).mpr (List.mem_cons_of_mem _ h)) with e|ha
        · subst a
          exact False.elim (Nat.lt_irrefl _ (ry x h))
        · exact ha

def maskFactors (start : Nat) : Bits→List Nat
  | [] => []
  | b::bs => if b then start::maskFactors (start+1) bs else maskFactors (start+1) bs

theorem mask_factors_bounds {start a : Nat} {s : Bits}
    (h : a∈maskFactors start s) : start≤a ∧ a<start+s.length := by
  induction s generalizing start with
  | nil => simp [maskFactors] at h
  | cons b bs ih =>
    cases b with
    | false =>
      have h' : a∈maskFactors (start+1) bs := h
      obtain ⟨l,r⟩ := ih h'
      simp only [List.length_cons]
      omega
    | true =>
      change a∈start::maskFactors (start+1) bs at h
      rcases List.mem_cons.mp h with rfl|h
      · simp
      · obtain ⟨l,r⟩ := ih h
        simp only [List.length_cons]
        omega

theorem mask_factors_length (start : Nat) (s : Bits) :
    (maskFactors start s).length≤s.length := by
  induction s generalizing start with
  | nil => simp [maskFactors]
  | cons b bs ih =>
    have h := ih (start+1)
    cases b <;> simp [maskFactors] <;> omega

theorem mask_factors_strict (start : Nat) (s : Bits) : (maskFactors start s).Pairwise (·<·) := by
  induction s generalizing start with
  | nil => simp [maskFactors]
  | cons b bs ih =>
    cases b with
    | false => exact ih _
    | true =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih _⟩
      intro a h
      have l := (mask_factors_bounds h).1
      omega

theorem mask_factors_fixed (start : Nat) (s : Bits) :
    normalizeFactors false (maskFactors start s)=maskFactors start s :=
  strict_lists_eq (normalize_strict _ _) (mask_factors_strict _ _) (normalize_and_mem _)

theorem mask_factors_union_mem {start : Nat} {s t : Bits} (len : s.length=t.length) (a : Nat) :
    a∈maskFactors start (union s t) ↔ a∈maskFactors start s ∨ a∈maskFactors start t := by
  induction s generalizing t start with
  | nil =>
    cases t with
    | nil => simp [union,maskFactors]
    | cons b bs => simp at len
  | cons b bs ih =>
    cases t with
    | nil => simp at len
    | cons c cs =>
      have l : bs.length=cs.length := by simpa using len
      have h := ih (start := start+1) l
      cases b <;> cases c <;> simp [union,maskFactors] at h ⊢ <;> grind

/-- Exact support multiplication in the Boolean quotient x²=x.
The two source index lists may share any number of variables. -/
theorem normalize_mask_union {start : Nat} {s t : Bits} (len : s.length=t.length) :
    normalizeFactors false (maskFactors start s++maskFactors start t)=maskFactors start (union s t) := by
  apply strict_lists_eq (normalize_strict _ _) (mask_factors_strict _ _)
  intro a
  rw [normalize_and_mem,List.mem_append,mask_factors_union_mem len]

/-- At fixed mask width the ordered factor-list representation is
injective, including masks with leading or trailing zero bits. -/
theorem mask_factors_injective {start : Nat} {s t : Bits}
    (len : s.length=t.length) (eq : maskFactors start s=maskFactors start t) : s=t := by
  induction s generalizing t start with
  | nil =>
    cases t with
    | nil => rfl
    | cons c cs => simp at len
  | cons b bs ih =>
    cases t with
    | nil => simp at len
    | cons c cs =>
      have l : bs.length=cs.length := by simpa using len
      cases b <;> cases c
      · have q : maskFactors (start+1) bs=maskFactors (start+1) cs := eq
        rw [ih l q]
      · have q : maskFactors (start+1) bs=start::maskFactors (start+1) cs := eq
        have mem : start∈maskFactors (start+1) bs := by rw [q]; simp
        have lo := (mask_factors_bounds mem).1
        omega
      · have q : start::maskFactors (start+1) bs=maskFactors (start+1) cs := eq
        have mem : start∈maskFactors (start+1) cs := by rw [← q]; simp
        have lo := (mask_factors_bounds mem).1
        omega
      · have q : start::maskFactors (start+1) bs=start::maskFactors (start+1) cs := eq
        rw [ih l (List.cons.inj q).2]

end PvsNP.CNF.ResolutionProof
