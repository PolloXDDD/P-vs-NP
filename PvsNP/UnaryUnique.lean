import PvsNP.UnaryWidth

/-! The compression output has no repeated keys and no pair which
differs only at one variable. The latter condition is local, not
a general minimum-rank guarantee. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight

theorem add_key_provenance {p : Int} {a t : Term} {s : Sum}
    (h : a∈addKey p t s) : a.1=t.1 ∨ ∃ u∈s,a.1=u.1 := by
  induction s with
  | nil =>
    simp [addKey] at h
    have e := congrArg (fun z : Term => z.1) h
    exact Or.inl e
  | cons u us ih =>
    unfold addKey at h
    split at h
    next eq =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inl ((congrArg Prod.fst e).trans eq)
      · exact Or.inr ⟨a,by simp [hm],rfl⟩
    next ne =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inr ⟨u,by simp,congrArg Prod.fst e⟩
      · rcases ih hm with e | ⟨z,hz,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨z,by simp [hz],e⟩

def Unique (s : Sum) : Prop := s.Pairwise (fun t u => t.1≠u.1)

theorem add_key_unique {p : Int} {s : Sum} (h : Unique s) (t : Term) :
    Unique (addKey p t s) := by
  induction s with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold addKey
    split
    next same => exact List.pairwise_cons.mpr ⟨head,tail⟩
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases add_key_provenance hb with eq | ⟨c,hc,eq⟩
      · exact fun ne => diff (ne.trans eq)
      · exact fun ne => head c hc (ne.trans eq)

theorem consolidate_unique (p : Int) (s : Sum) : Unique (consolidate p s) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons t ts ih => exact add_key_unique ih t

theorem compact_unique (p : Int) (s : Sum) : Unique (compact p s) :=
  List.Pairwise.filter live (consolidate_unique p (s.map cleanTerm))

theorem compress_loop_unique (p : Int) (fuel : Nat) {s : Sum} (h : Unique s) :
    Unique (compressLoop p fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold compressLoop
    split
    next => exact h
    next t e => exact ih (compact_unique p t)

theorem compress_unique (p : Int) (s : Sum) : Unique (compress p s) :=
  compress_loop_unique p _ (compact_unique p s)

theorem compressed_no_diff {p : Int} {s : Sum} (h : AllCanonical s) :
    (compress p s).Pairwise (fun t u => ∀ x,without x t.1≠without x u.1) :=
  ((compress_unique p s).and (compressed_canonical_no_single_difference (p := p) h)).imp
    (fun ⟨ne,no⟩ => no ne)

end PvsNP.CNF.UnaryWeight
