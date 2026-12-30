import PvsNP.CutRank.Packing
import PvsNP.SignedComponents

/-!
The grid remains one piece under the actual component extraction.
The component may reorder clauses. The lower bound only needs
pointwise logical equivalence and coverage of its literals.
-/
set_option autoImplicit false
namespace PvsNP.CutRank
open CNF CNF.DecisionDiagram CNF.DecisionDiagram.Grid
open CNF.DecisionDiagram.Branching.CoverTable.Signed
open CNF.AssignmentGluing (Uses)

theorem pieces_separate (f : Formula) :
    (components f).Pairwise (fun g h => ∀ i, Uses g i → Uses h i → False) := by
  induction f with
  | nil => simp [components]
  | cons c cs ih =>
    rw [components,insertPiece,List.pairwise_cons]
    exact ⟨fun _ hg _ u v => merge_separate (components_independent cs) hg u v,
      ih.filter _⟩

theorem piece_inhabited {f g : Formula} (hg : g ∈ components f) : ∃ c, c ∈ g := by
  induction f with
  | nil => simp [components] at hg
  | cons c cs ih =>
    rw [components,insertPiece,List.mem_cons] at hg
    rcases hg with rfl | ht
    · exact ⟨c,List.mem_cons_self ..⟩
    · exact ih (List.mem_filter.mp ht).1

def SameClauses (f g : Formula) : Prop := ∀ c, c ∈ f ↔ c ∈ g

theorem SameClauses.equiv {f g : Formula} (h : SameClauses f g) (a : Nat → Bool) :
    Residual.satisfies a f ↔ Residual.satisfies a g :=
  ⟨fun yes c hc => yes c ((h c).mpr hc),fun yes c hc => yes c ((h c).mp hc)⟩

def pair (e : Edge) : Clause := [⟨e.1,true⟩,⟨e.2,true⟩]

theorem find_edge {n : Nat} {f : Formula} {e : Edge} (same : SameClauses f (grid n))
    (he : e ∈ edges n) :
    ∃ g ∈ components f, pair e ∈ g :=
  List.mem_flatten.mp ((components_mem f _).mpr ((same _).mpr
    (List.mem_map.mpr ⟨e,he,rfl⟩)))

theorem uses_ends {g : Formula} {e : Edge} (h : pair e ∈ g) :
    Uses g e.1 ∧ Uses g e.2 :=
  ⟨⟨_,h,⟨e.1,true⟩,by simp [pair],rfl⟩,⟨_,h,⟨e.2,true⟩,by simp [pair],rfl⟩⟩

theorem propagate {f g : Formula} {n : Nat} (same : SameClauses f (grid n))
    (hg : g ∈ components f) {e : Edge} (he : e ∈ edges n) (x : Uses g e.1) :
    Uses g e.2 := by
  obtain ⟨h,hh,hc⟩ := find_edge same he
  obtain ⟨u,v⟩ := uses_ends hc
  exact (components_independent f g hg h hh e.1 x u).symm ▸ v

theorem uses_grid {f g : Formula} {n : Nat} (same : SameClauses f (grid n))
    (hg : g ∈ components f) (start : Uses g (cell n 0 0))
    {r c : Nat} (hr : r < n) (hc : c < n) :
    Uses g (cell n r c) := by
  have col : Uses g (cell n r 0) := by
    induction r with
    | zero => exact start
    | succ r ih =>
      exact propagate same hg (axis_mem (n := n) (v := true) (r := 0) (by omega) hr)
        (ih (by omega))
  induction c with
  | zero => exact col
  | succ c ih =>
    exact propagate same hg (axis_mem (v := false) hr hc) (ih (by omega))

theorem all_pieces_eq {f g : Formula} {n : Nat} (same : SameClauses f (grid n))
    (hg : g ∈ components f) (start : Uses g (cell n 0 0))
    {p : Formula} (hp : p ∈ components f) : p = g := by
  obtain ⟨cl,hcl⟩ := piece_inhabited hp
  have mem := (same cl).mp ((components_mem f cl).mp
    (List.mem_flatten.mpr ⟨p,hp,hcl⟩))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have here : Uses p e.1 := (uses_ends (e := e) hcl).1
  apply components_independent f p hp g hg e.1 here
  obtain ⟨v,r,c,hr,hc,rfl⟩ := edge_spec he
  cases v
  · exact uses_grid same hg start hr (by omega)
  · exact uses_grid same hg start (by omega) hr

/-- Repeated or permuted clauses are permitted. The output list has
    length one, so a short-circuit cannot skip the hard piece. -/
theorem grid_component {f : Formula} {n : Nat} (hn : 2 ≤ n)
    (same : SameClauses f (grid n)) :
    ∃ g, components f = [g] ∧ SameClauses g (grid n) := by
  obtain ⟨g,hg,hc⟩ := find_edge same (axis_mem (n := n) (v := false) (r := 0) (c := 0)
    (by omega) hn)
  have start : Uses g (cell n 0 0) := (uses_ends hc).1
  have eq : components f = [g] := by
    have all : ∀ p ∈ components f, p = g := fun _ hp => all_pieces_eq same hg start hp
    have sep := pieces_separate f
    cases e : components f with
    | nil => simp [e] at hg
    | cons p ps =>
      rw [e] at all sep
      have ep := all p (List.mem_cons_self ..)
      subst p
      cases ps with
      | nil => rfl
      | cons q qs =>
        have eq := all q (by simp)
        subst q
        exact False.elim ((List.pairwise_cons.mp sep).1 g (by simp) _ start start)
  refine ⟨g,eq,fun c => ?_⟩
  have mem := (components_mem f c).trans (same c)
  simpa [eq] using mem

theorem grid_after_components {f : Formula} {n : Nat} (hn : 2 ≤ n)
    (same : SameClauses f (grid n)) :
    ∃ g, components f = [g] ∧
      2^((n/2)^2) ≤ (distinct g (scope g)).length ∧
      2^((n/2)^2+1) ≤ nodes g (scope g) + 1 := by
  obtain ⟨g,eq,s⟩ := grid_component hn same
  exact ⟨g,eq,grid_stats s.equiv (scope_covers g)⟩

theorem no_poly_component_nodes (coef degree threshold : Nat) :
    ∃ n, threshold ≤ n ∧ 2 ≤ n ∧ ∃ g, components (grid n) = [g] ∧
      coef * ((formulaCode (grid n)).length + 1)^degree < nodes g (scope g) := by
  obtain ⟨n,large,hn,lt⟩ := grid_growth coef degree threshold
  obtain ⟨g,eq,_,bound⟩ := grid_after_components (f := grid n) hn (fun _ => Iff.rfl)
  have sq : n/2 ≤ (n/2)^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_left (n/2) (show 1 ≤ n/2 by omega)
  have low := Nat.pow_le_pow_right (n := 2) (by decide)
    (show (n+7)/8 ≤ (n/2)^2 by omega)
  rw [Nat.pow_succ] at bound
  exact ⟨n,large,hn,g,eq,by omega⟩

end PvsNP.CutRank
