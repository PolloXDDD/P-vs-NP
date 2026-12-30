import PvsNP.InducedMatching

/-! A constructive greedy bridge from cut edges to induced matchings.
If each candidate conflicts with at most K other candidates, a large
cut forces a large exact diagram. The hypothesis is explicit and
checkable; no existence of an expander family is assumed here. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram

def greedy {α : Type} (conflict : α → α → Bool) : Nat → List α → List α
  | 0,_ => []
  | _+1,[] => []
  | fuel+1,x::xs =>
    x::greedy conflict fuel (xs.filter fun y => !(conflict x y))

theorem greedy_sublist {α : Type} (c : α → α → Bool) (fuel : Nat)
    (xs : List α) : (greedy c fuel xs).Sublist xs := by
  induction fuel generalizing xs with
  | zero => simp [greedy]
  | succ n ih =>
    cases xs with
    | nil => simp [greedy]
    | cons x xs =>
      change (x::greedy c n (xs.filter fun y => !(c x y))).Sublist (x::xs)
      exact List.Sublist.cons_cons x ((ih _).trans List.filter_sublist)

theorem greedy_independent {α : Type} (c : α → α → Bool)
    (fuel : Nat) (xs : List α) :
    (greedy c fuel xs).Pairwise (fun x y => c x y=false) := by
  induction fuel generalizing xs with
  | zero => simp [greedy]
  | succ n ih =>
    cases xs with
    | nil => simp [greedy]
    | cons x xs =>
      rw [greedy,List.pairwise_cons]
      refine ⟨?_,ih _⟩
      intro y hy
      have mem := (greedy_sublist c n _).subset hy
      have h := (List.mem_filter.mp mem).2
      cases e : c x y
      · rfl
      · simp [e] at h

theorem partition_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length+(xs.filter fun y => !(p y)).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons]
    cases e : p x <;> simp <;> omega

def ConflictBound {α : Type} (c : α → α → Bool) (k : Nat) (xs : List α) : Prop :=
  ∀ x∈xs, (xs.filter (c x)).length≤k

theorem conflict_bound_sublist {α : Type} {c : α → α → Bool}
    {k : Nat} {ys xs : List α}
    (h : ConflictBound c k xs) (sub : ys.Sublist xs) :
    ConflictBound c k ys := by
  intro y hy
  exact Nat.le_trans (sub.filter (c y)).length_le (h y (sub.subset hy))

theorem greedy_size {α : Type} (c : α → α → Bool) (fuel k : Nat)
    (xs : List α) (enough : xs.length≤fuel) (h : ConflictBound c k xs) :
    xs.length≤(k+1)*(greedy c fuel xs).length := by
  induction fuel generalizing xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      let tail := xs.filter fun y => !(c x y)
      have le : tail.length≤n := by
        have a := List.length_filter_le (fun y => !(c x y)) xs
        change tail.length≤xs.length at a
        simp at enough
        omega
      have sub : tail.Sublist (x::xs) := List.Sublist.cons x List.filter_sublist
      have bound := ih tail le (conflict_bound_sublist h sub)
      have cut : (xs.filter (c x)).length≤k := by
        have h₀ := h x (by simp)
        have sub : xs.Sublist (x::xs) := List.Sublist.cons x (List.Sublist.refl xs)
        exact Nat.le_trans (sub.filter (c x)).length_le h₀
      have part := partition_length (c x) xs
      change (xs.filter (c x)).length + tail.length = xs.length at part
      change xs.length+1≤(k+1)*((greedy c n tail).length+1)
      rw [Nat.mul_add]
      omega

end PvsNP.CNF.DecisionDiagram

namespace PvsNP.CNF.DecisionDiagram

def near (es : List Edge) (x y : Nat) : Bool :=
  x==y || es.contains (x,y) || es.contains (y,x)

def conflicts (es : List Edge) (e f : Edge) : Bool :=
  near es e.1 f.1 || near es e.1 f.2 ||
  near es e.2 f.1 || near es e.2 f.2

theorem near_false {es : List Edge} {x y : Nat} (h : near es x y=false) :
    x≠y ∧ (x,y)∉es ∧ (y,x)∉es := by
  simpa [near,Bool.or_eq_false_iff,ne_eq,and_assoc] using h

theorem near_symm (es : List Edge) (x y : Nat) :
    near es x y=near es y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [near,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ((h|h)|h)
    · exact .inl (.inl h.symm)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h|h)|h)
    · exact .inl (.inl h.symm)
    · exact .inr h
    · exact .inl (.inr h)

theorem conflicts_symm (es : List Edge) (e f : Edge) :
    conflicts es e f=conflicts es f e := by
  unfold conflicts
  rw [near_symm es e.1 f.1,near_symm es e.1 f.2,
    near_symm es e.2 f.1,near_symm es e.2 f.2]
  simp [Bool.or_comm,Bool.or_left_comm,Bool.or_assoc]

theorem conflicts_false {es : List Edge} {e f : Edge}
    (h : conflicts es e f=false) (x y : Nat)
    (hx : x=e.1 ∨ x=e.2) (hy : y=f.1 ∨ y=f.2) :
    x≠y ∧ (x,y)∉es ∧ (y,x)∉es := by
  simp only [conflicts,Bool.or_eq_false_iff] at h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact near_false h.1.1.1
  · exact near_false h.1.1.2
  · exact near_false h.1.2
  · exact near_false h.2

theorem independent_distinct {es ms : List Edge}
    (h : ms.Pairwise (fun e f => conflicts es e f=false))
    {e f : Edge} (he : e∈ms) (hf : f∈ms) (ne : e≠f) :
    conflicts es e f=false := by
  induction ms with
  | nil => simp at he
  | cons a as ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp he with rfl | me <;>
      rcases List.mem_cons.mp hf with eq | mf
    · exact False.elim (ne eq.symm)
    · exact front _ mf
    · subst f
      rw [conflicts_symm]
      exact front _ me
    · exact ih tail me mf

theorem independent_lefts {es ms : List Edge}
    (h : ms.Pairwise (fun e f => conflicts es e f=false)) :
    (lefts ms).Nodup := by
  unfold lefts
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact h.imp (fun c => (conflicts_false c _ _ (.inl rfl) (.inl rfl)).1)

theorem independent_rights {es ms : List Edge}
    (h : ms.Pairwise (fun e f => conflicts es e f=false)) :
    (rights ms).Nodup := by
  unfold rights
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact h.imp (fun c => (conflicts_false c _ _ (.inr rfl) (.inr rfl)).1)

theorem endpoint_from_pair {ms : List Edge} {i : Nat}
    (h : endpoint ms i) : ∃ e∈ms, i=e.1 ∨ i=e.2 := by
  rcases h with hl | hr
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp hl
    exact ⟨e,he,.inl eq.symm⟩
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp hr
    exact ⟨e,he,.inr eq.symm⟩

theorem independent_induced {es ms : List Edge}
    (h : ms.Pairwise (fun e f => conflicts es e f=false))
    (edges : ∀ e∈ms, e∈es ∨ (e.2,e.1)∈es)
    (loopless : ∀ e∈es, e.1≠e.2) : Induced es ms := by
  refine ⟨edges,?_⟩
  intro g hg h₁ h₂
  obtain ⟨e,he,xe⟩ := endpoint_from_pair h₁
  obtain ⟨f,hf,yf⟩ := endpoint_from_pair h₂
  by_cases eq : e=f
  · subst f
    rcases xe with x | x <;> rcases yf with y | y
    · exact False.elim (loopless g hg (x.trans y.symm))
    · have same : g=e := Prod.ext x y
      exact .inl (same.symm ▸ he)
    · have same : (g.2,g.1)=e := Prod.ext y x
      exact .inr (same.symm ▸ he)
    · exact False.elim (loopless g hg (x.trans y.symm))
  · have no := conflicts_false (independent_distinct h he hf eq) g.1 g.2 xe yf
    exact False.elim (no.2.1 (by simpa using hg))

/-- Directly executable greedy selection turns any certified
    conflict-bound cut into the exponential state lower bound. -/
theorem greedy_cut_width {w : Nat} (d : Diagram w)
    (es candidates : List Edge) (pre post : List Nat) (k : Nat)
    (ac : Across pre post candidates) (disj : ∀ i∈post, i∉pre)
    (edges : ∀ e∈candidates, e∈es ∨ (e.2,e.1)∈es)
    (loopless : ∀ e∈es, e.1≠e.2)
    (bound : ConflictBound (conflicts es) k candidates)
    (correct : RepresentsGraph d es pre post) :
    let ms := greedy (conflicts es) candidates.length candidates
    candidates.length≤(k+1)*ms.length ∧ 2^ms.length≤w := by
  dsimp only
  let ms := greedy (conflicts es) candidates.length candidates
  have sub := greedy_sublist (conflicts es) candidates.length candidates
  have indep := greedy_independent (conflicts es) candidates.length candidates
  refine ⟨greedy_size _ _ _ _ (Nat.le_refl _) bound,?_⟩
  exact induced_matching_width d es ms pre post
    (independent_lefts indep) (independent_rights indep)
    (fun e h => ac e (sub.subset h)) disj
    (independent_induced indep (fun e h => edges e (sub.subset h)) loopless)
    correct

end PvsNP.CNF.DecisionDiagram
