import PvsNP.BooleanPCSparseBarrier
import PvsNP.BooleanPCMultiply
import PvsNP.ResolutionMask
import PvsNP.ResolutionAlgebra

/-! Width-bounded ordinary resolution simulates in polynomial calculus
without introducing extra gate records. Width counts distinct
variables, so repeated literals do not inflate the row degree. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open VariableElimination (strip resolve)
open ResolutionProof (valid)

def clauseWidth (c : Clause) : Nat := (InterfaceTable.clauseScope c).length

def boundedWidth (W : Nat) (f : Formula) : Prop := ∀ c∈f,clauseWidth c≤W

theorem scope_strip_le (x : Nat) (c : Clause) : clauseWidth (strip x c)≤clauseWidth c := by
  apply (PvsNP.CutRank.nodup_unique ((strip x c).map Literal.index)).length_le_of_subset
  intro i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l,(List.mem_filter.mp hl).1,rfl⟩)

theorem clause_row_cap {m W : Nat} {c : Clause} (bd : ∀ l∈c,l.index<m)
    (cw : clauseWidth c≤W) : degreeOK m W (reduce (clauseFalse m c))=true := by
  have fit : BooleanPolynomial.Bounded m [c] := by
    intro p hp
    simp at hp
    subst p
    exact bd
  have scope : ∀ p∈[c],(InterfaceTable.clauseScope p).length≤W := by
    intro p hp
    simp at hp
    subst p
    exact cw
  exact polynomial_inputs_cap fit scope _ (by simp [polynomialInputs])

theorem reduced_false_eval {m : Nat} {c : Clause} {a : Bits}
    (al : a.length=m) (bd : ∀ l∈c,l.index<m) :
    odd (eval a (reduce (clauseFalse m c)))=odd (ResolutionProof.falseVal a c) := by
  rw [odd_reduce,←al,eval_clause_false a c (fun l hl => by rw [al]; exact bd l hl)]
  rfl

theorem resolved_row_equiv {m x : Nat} {p q : Clause}
    (pb : ∀ l∈p,l.index<m) (qb : ∀ l∈q,l.index<m) (v : valid x p q=true) :
    Equivalent m
      (reduce (mul (reduce (clauseFalse m p)) (reduce (clauseFalse m (strip x q)))++
        mul (reduce (clauseFalse m q)) (reduce (clauseFalse m (strip x p)))))
      (reduce (clauseFalse m (resolve x p q))) := by
  intro a al
  have fp (c : Clause) : Fits a.length (reduce (clauseFalse m c)) := by
    rw [al]
    exact fits_reduce (fits_clause_false _ _)
  have ps : ∀ l∈strip x p,l.index<m := fun l hl => pb l (List.mem_filter.mp hl).1
  have qs : ∀ l∈strip x q,l.index<m := fun l hl => qb l (List.mem_filter.mp hl).1
  have rs : ∀ l∈resolve x p q,l.index<m := by
    intro l hl
    exact (List.mem_append.mp hl).elim (ps l) (qs l)
  rw [odd_reduce,eval_append,odd_add,eval_mul (fp p) (fp (strip x q)),
    eval_mul (fp q) (fp (strip x p)),odd_mul,odd_mul,reduced_false_eval al pb,
    reduced_false_eval al qb,reduced_false_eval al ps,reduced_false_eval al qs,
    reduced_false_eval al rs,ResolutionProof.resolve_identity a x p q v,odd_add,odd_mul,odd_mul]

theorem derive_resolved_row {m W x : Nat} {inputs : List Poly} {p q : Clause}
    (pb : ∀ l∈p,l.index<m) (qb : ∀ l∈q,l.index<m) (v : valid x p q=true)
    (pw : clauseWidth p≤W) (qw : clauseWidth q≤W)
    (resw : clauseWidth (resolve x p q)≤W)
    (hp : Derivable m (2*W) inputs (reduce (clauseFalse m p)))
    (hq : Derivable m (2*W) inputs (reduce (clauseFalse m q))) :
    Derivable m (2*W) inputs (reduce (clauseFalse m (resolve x p q))) := by
  have ps : ∀ l∈strip x p,l.index<m := fun l hl => pb l (List.mem_filter.mp hl).1
  have qs : ∀ l∈strip x q,l.index<m := fun l hl => qb l (List.mem_filter.mp hl).1
  have rs : ∀ l∈resolve x p q,l.index<m := by
    intro l hl
    exact (List.mem_append.mp hl).elim (ps l) (qs l)
  have left := hp.poly_mul (clause_row_cap pb pw)
    (clause_row_cap qs (Nat.le_trans (scope_strip_le x q) qw))
    (fun _ ht => reduce_one ht) (by omega : W+W≤2*W)
  have right := hq.poly_mul (clause_row_cap qb qw)
    (clause_row_cap ps (Nat.le_trans (scope_strip_le x p) pw))
    (fun _ ht => reduce_one ht) (by omega : W+W≤2*W)
  exact .equiv (.add left right) (cap_mono (clause_row_cap rs resw) (by omega))
    (resolved_row_equiv pb qb v)

theorem resolution_run_derive {m W : Nat} {inputs : List Poly}
    {f out : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded m f) (width : boundedWidth W out)
    (initial : ∀ c∈f,Derivable m (2*W) inputs (reduce (clauseFalse m c)))
    (ok : ResolutionProof.run f ss=some out) :
    ∀ c∈out,Derivable m (2*W) inputs (reduce (clauseFalse m c)) := by
  induction ss generalizing f with
  | nil =>
    simp [ResolutionProof.run] at ok
    subst out
    exact initial
  | cons s ss ih =>
    cases e : ResolutionProof.step f s with
    | none => simp [ResolutionProof.run,e] at ok
    | some g =>
      have rest : ResolutionProof.run g ss=some out := by
        simpa [ResolutionProof.run,e] using ok
      apply ih (ResolutionProof.Mask.step_bounded e bd) _ rest
      intro c hc
      obtain ⟨p,q,hp,hq,v,defg⟩ := ResolutionProof.step_spec e
      rw [defg] at hc
      rcases List.mem_append.mp hc with old|new
      · exact initial c old
      · simp at new
        subst c
        have pm := List.mem_of_getElem? hp
        have qm := List.mem_of_getElem? hq
        exact derive_resolved_row (bd p pm) (bd q qm) v
          (width p (ResolutionProof.run_subset rest p (ResolutionProof.step_subset e p pm)))
          (width q (ResolutionProof.run_subset rest q (ResolutionProof.step_subset e q qm)))
          (width _ (ResolutionProof.run_subset rest _ (by rw [defg]; simp)))
          (initial p pm) (initial q qm)

/-- Actual chronological run, including all previously stored clauses.
No extra gate variables are introduced by this simulation. -/
theorem resolution_width_refutation {m W : Nat} {f out : Formula}
    {ss : List ResolutionProof.Step} (bd : BooleanPolynomial.Bounded m f)
    (width : boundedWidth W out) (ok : ResolutionProof.run f ss=some out)
    (empty : []∈out) :
    Derivable m (2*W) (polynomialInputs m f) (constant m 1) := by
  have h := resolution_run_derive bd width
    (inputs := polynomialInputs m f)
    (fun c hc => Derivable.input (List.mem_map.mpr ⟨c,hc,rfl⟩)
      (cap_mono (clause_row_cap (bd c hc) (width c (ResolutionProof.run_subset ok c hc))) (by omega)))
    ok [] empty
  exact .equiv h (degree_constant _ _) (reduce_equiv _ _)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
