import PvsNP.BooleanPCChronological

/-! Restriction maps an entire stored trace row-for-row. No copy of
a shared subderivation is made. This is the trace-level prerequisite
for the sparse monomial-size versus degree argument. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

def restrictedRows (i : Nat) (b : Bool) (rows : List Poly) : List Poly :=
  rows.map (restricted i b)

theorem RowRule.restrict {n d : Nat} {inputs rows : List Poly} {r : Poly}
    (rule : RowRule n inputs rows r) (cap : degreeOK n d r=true)
    (premises : ∀ p∈inputs,degreeOK n d p=true)
    (prior : ∀ p∈rows,degreeOK n d p=true) {i : Nat} (hi : i<n) (b : Bool) :
    RowRule n (restrictedInputs i b inputs) (restrictedRows i b rows) (restricted i b r) := by
  have rf := degreeOK_fits cap
  cases rule with
  | zero eq =>
    exact .zero (restricted_equiv (by simp [Fits]) rf eq hi b)
  | input mem eq =>
    exact .input (List.mem_map.mpr ⟨_,mem,rfl⟩)
      (restricted_equiv (degreeOK_fits (premises _ mem)) rf eq hi b)
  | copy mem eq =>
    exact .copy (List.mem_map.mpr ⟨_,mem,rfl⟩)
      (restricted_equiv (degreeOK_fits (prior _ mem)) rf eq hi b)
  | add mp mq eq =>
    have pc := prior _ mp
    have qc := prior _ mq
    have e := restricted_add (degreeOK_fits pc) (degreeOK_fits qc) hi b
    have e' := restricted_equiv (degreeOK_fits (cap_reduce (cap_append pc qc))) rf eq hi b
    exact .add (List.mem_map.mpr ⟨_,mp,rfl⟩) (List.mem_map.mpr ⟨_,mq,rfl⟩)
      (fun a al => (e a al).trans (e' a al))
  | multiply mem hl eq =>
    rename_i p l
    have pc := prior _ mem
    have pf := degreeOK_fits pc
    have legal := degree_of_equiv (fits_mul pf (fits_literal _ _)) rf
      (fun a al => (odd_reduce a _).symm.trans (eq a al)) cap
    have e' := restricted_equiv (degreeOK_fits legal) rf eq hi b
    by_cases ne : i≠l.index
    · have e := (restricted_product_other pc legal hi hl ne b).2
      exact .multiply (List.mem_map.mpr ⟨_,mem,rfl⟩) hl (fun a al => (e a al).trans (e' a al))
    · rcases l with ⟨j,s⟩
      have e : i=j := Classical.byContradiction ne
      subst j
      have ev := restricted_product_self pc hi b s legal
      by_cases same : b==s
      · apply RowRule.zero
        intro a al
        apply Eq.trans _ (e' a al)
        simpa [same,product] using ev a al
      · apply RowRule.copy (p := restricted i b p) (List.mem_map.mpr ⟨_,mem,rfl⟩)
        intro a al
        apply Eq.trans _ (e' a al)
        simpa [same,product] using ev a al

theorem Chronological.restrict {n d : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) (premises : ∀ p∈inputs,degreeOK n d p=true)
    {i : Nat} (hi : i<n) (b : Bool) :
    Chronological n d (restrictedInputs i b inputs) (restrictedRows i b rows) := by
  induction h with
  | nil => exact .nil
  | snoc prior rule cap _ ih =>
    simp only [restrictedRows,List.map_append,List.map_cons,List.map_nil]
    exact .snoc ih (rule.restrict cap premises prior.cap hi b)
      (restricted_cap cap i b) (normal_reduce _)

def RefutingTrace (n d : Nat) (inputs rows : List Poly) : Prop :=
  Chronological n d inputs rows ∧ constant n 1∈rows

theorem checked_refuting_trace {n d : Nat} {f : Formula} {ss : List Step}
    (h : Calculus.verify n d f ss=true) :
    ∃ rows,replay n d f ss []=some rows ∧ RefutingTrace n d (polynomialInputs n f) rows := by
  have ok := (Bool.and_eq_true_iff.mp h).2
  cases e : replay n d f ss [] with
  | none => simp [e] at ok
  | some rows =>
    rw [e] at ok
    exact ⟨rows,rfl,replay_chronological .nil e,List.contains_iff_mem.mp ok⟩

theorem restrict_constant {n i : Nat} (hi : i<n) (b : Bool) :
    restricted i b (constant n 1)=constant n 1 := by
  apply reduced_constant (degreeOK_fits (restrict_cap (degree_constant n 0) i b))
  intro a al
  rw [eval_restrict (fits_constant n 1) al hi]
  have sl : (a.set i b).length=n := List.length_set.trans al
  rw [←sl,eval_constant,List.length_set,eval_constant]

theorem RefutingTrace.restrict {n d : Nat} {inputs rows : List Poly}
    (h : RefutingTrace n d inputs rows) (premises : ∀ p∈inputs,degreeOK n d p=true)
    {i : Nat} (hi : i<n) (b : Bool) :
    RefutingTrace n d (restrictedInputs i b inputs) (restrictedRows i b rows) := by
  refine ⟨h.1.restrict premises hi b,List.mem_map.mpr ⟨constant n 1,h.2,restrict_constant hi b⟩⟩

theorem RefutingTrace.derive {n d : Nat} {inputs rows : List Poly}
    (h : RefutingTrace n d inputs rows) (premises : ∀ p∈inputs,degreeOK n d p=true) :
    Derivable n d inputs (constant n 1) := h.1.derive premises _ h.2

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
