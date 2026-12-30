import PvsNP.SignedFactors
import PvsNP.AssignmentGluing

/-! Executable decomposition into independent clause pieces, followed
by the signed-domain solver. An explicit Boolean independence check
guards the optimization; no unverified heuristic can change an answer. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
open AssignmentGluing (Uses usesB usesB_correct DisjointPieces)

def scope (f : Formula) : List Nat :=
  (canonicalOrder f).filter (usesB f)

theorem scope_mem (f : Formula) (i : Nat) :
    i∈scope f ↔ Uses f i := by
  rw [scope,List.mem_filter,usesB_correct]
  constructor
  · exact And.right
  · rintro ⟨c,hc,l,hl,rfl⟩
    exact ⟨canonical_covers f c hc l hl,⟨c,hc,l,hl,rfl⟩⟩

theorem scope_covers (f : Formula) : Covers f (scope f) := by
  intro c hc l hl
  exact (scope_mem f l.index).mpr ⟨c,hc,l,hl,rfl⟩

theorem scope_nodup (f : Formula) : (scope f).Nodup := by
  unfold scope
  exact List.Pairwise.filter _ List.nodup_range

def share (f g : Formula) : Bool :=
  (scope f).any (usesB g)

theorem share_exact (f g : Formula) :
    share f g=true ↔ ∃ i, Uses f i ∧ Uses g i := by
  simp only [share,List.any_eq_true,scope_mem,usesB_correct]

def insertPiece (c : Clause) (fs : List Formula) : List Formula :=
  let touches := fs.filter (share [c])
  let rest := fs.filter (fun f => !(share [c] f))
  (c::touches.flatten)::rest

def components : Formula → List Formula
  | [] => []
  | c::cs => insertPiece c (components cs)

theorem insert_mem (c x : Clause) (fs : List Formula) :
    x∈(insertPiece c fs).flatten ↔ x=c ∨ x∈fs.flatten := by
  simp only [insertPiece,List.flatten_cons,List.cons_append,List.mem_cons,List.mem_append]
  constructor
  · rintro (e | h | h)
    · exact Or.inl e
    · obtain ⟨f,hf,hx⟩ := List.mem_flatten.mp h
      exact Or.inr (List.mem_flatten.mpr ⟨f,(List.mem_filter.mp hf).1,hx⟩)
    · obtain ⟨f,hf,hx⟩ := List.mem_flatten.mp h
      exact Or.inr (List.mem_flatten.mpr ⟨f,(List.mem_filter.mp hf).1,hx⟩)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · obtain ⟨f,hf,hx⟩ := List.mem_flatten.mp h
      by_cases hit : share [c] f=true
      · exact Or.inr (Or.inl (List.mem_flatten.mpr ⟨f,List.mem_filter.mpr ⟨hf,hit⟩,hx⟩))
      · exact Or.inr (Or.inr (List.mem_flatten.mpr ⟨f,List.mem_filter.mpr ⟨hf,by simpa using hit⟩,hx⟩))

theorem components_mem (f : Formula) (c : Clause) :
    c∈(components f).flatten ↔ c∈f := by
  induction f with
  | nil => rfl
  | cons x xs ih => rw [components,insert_mem,ih,List.mem_cons]

def independent (fs : List Formula) : Bool :=
  fs.all (fun f => fs.all (fun g => f==g || !(share f g)))

theorem independent_correct {fs : List Formula} (h : independent fs=true) :
    DisjointPieces fs := by
  intro f hf g hg i hu hv
  have eq := List.all_eq_true.mp (List.all_eq_true.mp h f hf) g hg
  have common := (share_exact f g).mpr ⟨i,hu,hv⟩
  simpa [common] using eq

theorem sat_components (f : Formula) :
    Satisfiable f ↔ Satisfiable (components f).flatten := by
  constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a,?_⟩
  · intro c hc
    exact ha c ((components_mem f c).mp hc)
  · intro c hc
    exact ha c ((components_mem f c).mpr hc)

def countPiece (f : Formula) : Int :=
  fastCount f.length (compile f (scope f))

theorem countPiece_positive (f : Formula) : 0<countPiece f ↔ Satisfiable f := by
  rw [countPiece,fastCount_exact (compile_rectangular f _),
    algebraic_sat (compile_rectangular f _)]
  exact nonempty_correct (scope_covers f) (scope_nodup f)

def solvePieces (f : Formula) : Bool :=
  let fs := components f
  if independent fs then fs.all (fun g => decide (0<countPiece g))
  else decide (0<countPiece f)

theorem solvePieces_correct (f : Formula) :
    solvePieces f=true ↔ Satisfiable f := by
  unfold solvePieces
  dsimp only
  split
  next h =>
    rw [sat_components f,List.all_eq_true]
    constructor
    · intro yes
      apply AssignmentGluing.disjoint_gluing (independent_correct h)
      intro g hg
      exact (countPiece_positive g).mp (of_decide_eq_true (yes g hg))
    · rintro ⟨a,ha⟩ g hg
      apply decide_eq_true
      apply (countPiece_positive g).mpr
      exact ⟨a,fun c hc => ha c (List.mem_flatten.mpr ⟨g,hg,hc⟩)⟩
  next h =>
    rw [decide_eq_true_eq,countPiece_positive]

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
open AssignmentGluing (Uses usesB usesB_correct DisjointPieces)

theorem merge_uses {c : Clause} {fs : List Formula} {i : Nat}
    (h : Uses (c::(fs.filter (share [c])).flatten) i) :
    Uses [c] i ∨ ∃ f∈fs, share [c] f=true ∧ Uses f i := by
  obtain ⟨d,hd,l,hl,e⟩ := h
  rcases List.mem_cons.mp hd with rfl | hd
  · exact Or.inl ⟨d,by simp,l,hl,e⟩
  · obtain ⟨f,hf,hm⟩ := List.mem_flatten.mp hd
    exact Or.inr ⟨f,(List.mem_filter.mp hf).1,(List.mem_filter.mp hf).2,⟨d,hm,l,hl,e⟩⟩

theorem merge_separate {c : Clause} {fs : List Formula} (ind : DisjointPieces fs)
    {g : Formula} (hg : g∈fs.filter (fun f => !(share [c] f))) {i : Nat}
    (u : Uses (c::(fs.filter (share [c])).flatten) i) (v : Uses g i) : False := by
  obtain ⟨hg,no⟩ := List.mem_filter.mp hg
  rcases merge_uses u with hc | ⟨f,hf,yes,hu⟩
  · have sh := (share_exact [c] g).mpr ⟨i,hc,v⟩
    simp [sh] at no
  · have eq := ind f hf g hg i hu v
    subst g
    simp [yes] at no

theorem insert_independent {c : Clause} {fs : List Formula} (h : DisjointPieces fs) :
    DisjointPieces (insertPiece c fs) := by
  intro f hf g hg i u v
  simp only [insertPiece,List.mem_cons] at hf hg
  rcases hf with rfl | hf <;> rcases hg with rfl | hg
  · rfl
  · exact False.elim (merge_separate h hg u v)
  · exact False.elim (merge_separate h hf v u)
  · exact h f (List.mem_filter.mp hf).1 g (List.mem_filter.mp hg).1 i u v

theorem components_independent (f : Formula) : DisjointPieces (components f) := by
  induction f with
  | nil => intro g h; contradiction
  | cons c cs ih => exact insert_independent ih

theorem independent_complete {fs : List Formula} (h : DisjointPieces fs) :
    independent fs=true := by
  unfold independent
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro g hg
  by_cases eq : f=g
  · simp [eq]
  · have no : share f g=false := by
      cases e : share f g
      · rfl
      · obtain ⟨i,hu,hv⟩ := (share_exact f g).mp e
        exact False.elim (eq (h _ hf _ hg i hu hv))
    simp [no]

theorem component_guard_always_passes (f : Formula) : independent (components f)=true :=
  independent_complete (components_independent f)

theorem solvePieces_decomposes (f : Formula) :
    solvePieces f=(components f).all (fun g => decide (0<countPiece g)) := by
  simp [solvePieces,component_guard_always_passes]

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
