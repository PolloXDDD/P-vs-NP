import PvsNP.GreedyCut

/-! Convert ordinary neighborhood and crossing-incidence bounds into
the conflict budget used by the greedy cut theorem. The resulting
parameter is quadratic in degree, not in the number of vertices. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram

def neighbors (es : List Edge) (x : Nat) : List Nat :=
  (x :: (es.flatMap fun e =>
    (if e.1=x then [e.2] else []) ++ (if e.2=x then [e.1] else []))).eraseDups

theorem neighbors_exact (es : List Edge) (x y : Nat) :
    y∈neighbors es x ↔ near es x y=true := by
  simp only [neighbors,List.mem_eraseDups,List.mem_cons,List.mem_flatMap,
    List.mem_append,near,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro (rfl | ⟨e,he,hy⟩)
    · exact .inl (.inl rfl)
    · rcases hy with h | h
      · by_cases eq : e.1=x
        · simp [eq] at h
          have p : e=(x,y) := Prod.ext eq h.symm
          exact .inl (.inr (p ▸ he))
        · simp [eq] at h
      · by_cases eq : e.2=x
        · simp [eq] at h
          have p : e=(y,x) := Prod.ext h.symm eq
          exact .inr (p ▸ he)
        · simp [eq] at h
  · rintro ((eq|he)|he)
    · exact .inl eq.symm
    · exact .inr ⟨(x,y),he,.inl (by simp)⟩
    · exact .inr ⟨(y,x),he,.inr (by simp)⟩

def incident (cs : List Edge) (x : Nat) : List Edge :=
  cs.filter fun e => e.1==x || e.2==x

theorem incident_exact {cs : List Edge} {x : Nat} {e : Edge} :
    e∈incident cs x ↔ e∈cs ∧ (e.1=x ∨ e.2=x) := by
  simp [incident]

theorem flatMap_count {α β : Type} (f : α → List β) (xs : List α) (k : Nat)
    (h : ∀ x∈xs, (f x).length≤k) :
    (xs.flatMap f).length≤k*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun z hz => h z (by simp [hz]))
    have head := h x (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem conflict_subset {es cs : List Edge} {e f : Edge}
    (h : f∈cs.filter (conflicts es e)) :
    f∈((neighbors es e.1++neighbors es e.2).flatMap (incident cs)) := by
  obtain ⟨hf,hc⟩ := List.mem_filter.mp h
  simp only [conflicts,Bool.or_eq_true] at hc
  rcases hc with (((h|h)|h)|h)
  · exact List.mem_flatMap.mpr ⟨f.1,List.mem_append_left _
      ((neighbors_exact _ _ _).mpr h),(incident_exact).mpr ⟨hf,.inl rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨f.2,List.mem_append_left _
      ((neighbors_exact _ _ _).mpr h),(incident_exact).mpr ⟨hf,.inr rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨f.1,List.mem_append_right _
      ((neighbors_exact _ _ _).mpr h),(incident_exact).mpr ⟨hf,.inl rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨f.2,List.mem_append_right _
      ((neighbors_exact _ _ _).mpr h),(incident_exact).mpr ⟨hf,.inr rfl⟩⟩

/-- The parameter d bounds closed neighborhood size, and r bounds
    the number of candidate cut edges incident on one vertex.
    A candidate conflicts with at most 2*d*r candidates. -/
theorem degree_conflict_bound {es cs : List Edge} (nd : cs.Nodup)
    (d r : Nat) (deg : ∀ x, (neighbors es x).length≤d)
    (inc : ∀ x, (incident cs x).length≤r) :
    ConflictBound (conflicts es) (2*d*r) cs := by
  intro e _
  have sub := List.Nodup.length_le_of_subset
    (nd.filter (conflicts es e)) (fun _ h => conflict_subset h)
  have b := flatMap_count (incident cs) (neighbors es e.1++neighbors es e.2) r
    (fun x _ => inc x)
  have h : (neighbors es e.1++neighbors es e.2).length≤2*d := by
    simp only [List.length_append]
    have h₁ := deg e.1
    have h₂ := deg e.2
    omega
  exact Nat.le_trans sub (Nat.le_trans b (by
    rw [Nat.mul_comm (2*d) r]
    exact Nat.mul_le_mul_left r h))

/-- If a graph family has large crossing cuts and bounded degree,
    this theorem forces exponential width for every order whose cut
    has that property. The expansion property itself is not assumed
    to hold for arbitrary graphs. -/
theorem degree_cut_width {w : Nat} (machine : Diagram w)
    (es cs : List Edge) (pre post : List Nat)
    (nd : cs.Nodup) (d r : Nat)
    (deg : ∀ x, (neighbors es x).length≤d)
    (inc : ∀ x, (incident cs x).length≤r)
    (ac : Across pre post cs) (disj : ∀ x∈post, x∉pre)
    (edges : ∀ e∈cs, e∈es ∨ (e.2,e.1)∈es)
    (loopless : ∀ e∈es, e.1≠e.2)
    (correct : RepresentsGraph machine es pre post) :
    ∃ k : Nat, cs.length≤(2*d*r+1)*k ∧ 2^k≤w := by
  have h := greedy_cut_width machine es cs pre post (2*d*r) ac disj edges loopless
    (degree_conflict_bound nd d r deg inc) correct
  exact ⟨_,h⟩

end PvsNP.CNF.DecisionDiagram
