import PvsNP.BooleanPCMerge

/-! Chronological traces count stored rows once, even when a derived
row is reused many times. Equivalence permits normalized rows without
introducing artificial proof nodes. The numbered certificate checker
embeds into this relation. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

inductive RowRule (n : Nat) (inputs rows : List Poly) (r : Poly) : Prop
  | zero : Equivalent n [] r → RowRule n inputs rows r
  | input {p} : p∈inputs → Equivalent n p r → RowRule n inputs rows r
  | copy {p} : p∈rows → Equivalent n p r → RowRule n inputs rows r
  | add {p q} : p∈rows → q∈rows → Equivalent n (reduce (p++q)) r → RowRule n inputs rows r
  | multiply {p l} : p∈rows → l.index<n →
      Equivalent n (product n p l) r → RowRule n inputs rows r

def NormalRow (p : Poly) : Prop := Unique p ∧ ∀ t∈p,t.2=1

theorem normal_reduce (p : Poly) : NormalRow (reduce p) := ⟨reduce_unique _,fun _ => reduce_one⟩

inductive Chronological (n d : Nat) (inputs : List Poly) : List Poly → Prop
  | nil : Chronological n d inputs []
  | snoc {rows r} : Chronological n d inputs rows → RowRule n inputs rows r →
      degreeOK n d r=true → NormalRow r → Chronological n d inputs (rows++[r])

theorem Chronological.cap {n d : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) : ∀ p∈rows,degreeOK n d p=true := by
  induction h with
  | nil => simp
  | @snoc rows r _ _ cap _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with old|new
    · exact ih p old
    · have e : p=r := by simpa using new
      rw [e]
      exact cap

theorem Chronological.normal {n d : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) : ∀ p∈rows,NormalRow p := by
  induction h with
  | nil => simp
  | @snoc rows r _ _ _ norm ih =>
    intro p hp
    rcases List.mem_append.mp hp with old|new
    · exact ih p old
    · have e : p=r := by simpa using new
      rw [e]
      exact norm

theorem RowRule.derive {n d : Nat} {inputs rows : List Poly} {r : Poly}
    (rule : RowRule n inputs rows r) (cap : degreeOK n d r=true)
    (premises : ∀ p∈inputs,degreeOK n d p=true)
    (prior : ∀ p∈rows,Derivable n d inputs p) : Derivable n d inputs r := by
  cases rule with
  | zero eq => exact .equiv .zero cap eq
  | input mem eq => exact .equiv (.input mem (premises _ mem)) cap eq
  | copy mem eq => exact .equiv (prior _ mem) cap eq
  | add a b eq => exact .equiv (.add (prior _ a) (prior _ b)) cap eq
  | multiply mem hl eq =>
    have prev := prior _ mem
    have legal := degree_of_equiv (fits_mul (degreeOK_fits prev.cap) (fits_literal _ _))
      (degreeOK_fits cap) (fun a al => (odd_reduce a _).symm.trans (eq a al)) cap
    exact .equiv (.multiply prev hl legal) cap eq

theorem Chronological.derive {n d : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) (premises : ∀ p∈inputs,degreeOK n d p=true) :
    ∀ p∈rows,Derivable n d inputs p := by
  induction h with
  | nil => simp
  | @snoc rows r _ rule cap _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with old|new
    · exact ih p old
    · have e : p=r := by simpa using new
      rw [e]
      exact rule.derive cap premises ih

theorem next_chronological_rule {n d : Nat} {f : Formula} {rows : List Poly} {s : Step} {r : Poly}
    (h : next n d f rows s=some r) :
    RowRule n (polynomialInputs n f) rows r ∧ degreeOK n d r=true ∧ NormalRow r := by
  unfold next at h
  cases e : raw n d f rows s with
  | none => simp [e] at h
  | some p =>
    rw [e] at h
    change (if degreeOK n d (reduce p) then some (reduce p) else none)=some r at h
    split at h
    next cap =>
      have he := Option.some.inj h
      subst r
      refine ⟨?_,cap,normal_reduce _⟩
      cases s with
      | input i =>
        simp only [raw] at e
        cases ref : f[i]? with
        | none => simp [ref] at e
        | some c =>
          rw [ref] at e
          change (if (InterfaceTable.clauseScope c).length≤d then some (clauseFalse n c) else none)=some p at e
          split at e
          next =>
            have eq := Option.some.inj e
            subst p
            exact .input (List.mem_map.mpr ⟨c,List.mem_of_getElem? ref,rfl⟩) (fun _ _ => rfl)
          next => contradiction
      | add i j =>
        simp only [raw] at e
        cases a : rows[i]? with
        | none => simp [a] at e
        | some x =>
          cases b : rows[j]? with
          | none => simp [a,b] at e
          | some y =>
            simp [a,b] at e
            subst p
            exact .add (List.mem_of_getElem? a) (List.mem_of_getElem? b) (fun _ _ => rfl)
      | multiply i l =>
        simp only [raw] at e
        cases a : rows[i]? with
        | none => simp [a] at e
        | some x =>
          rw [a] at e
          change (if l.index<n then some (mul x (literalFalse n l)) else none)=some p at e
          split at e
          next hl =>
            have eq := Option.some.inj e
            subst p
            exact .multiply (List.mem_of_getElem? a) hl (fun _ _ => rfl)
          next => contradiction
    next => contradiction

theorem replay_chronological {n d : Nat} {f : Formula} {rows out : List Poly} {ss : List Step}
    (prior : Chronological n d (polynomialInputs n f) rows)
    (run : replay n d f ss rows=some out) :
    Chronological n d (polynomialInputs n f) out := by
  induction ss generalizing rows with
  | nil => simp [replay] at run; subst out; exact prior
  | cons s ss ih =>
    simp only [replay] at run
    cases e : next n d f rows s with
    | none => simp [e] at run
    | some r =>
      obtain ⟨rule,cap,norm⟩ := next_chronological_rule e
      exact ih (.snoc prior rule cap norm) (by simpa [e] using run)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
