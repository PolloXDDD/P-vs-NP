import PvsNP.BooleanDegreeHierarchy
import PvsNP.SelfReduction
import PvsNP.CNFDecode

/-! Adaptive degree search and exact witness extraction via the
existing self-reduction interface. Full-degree decision is exact
but may be exponential; a bounded-degree failure is NOT SAT. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree

def firstRefutation (n : Nat) (f : Formula) : Nat → Option (Nat × Bits)
  | 0 => (generate n 0 f).map fun w => (0,w)
  | d+1 =>
    match firstRefutation n f d with
    | some p => some p
    | none => (generate n (d+1) f).map fun w => (d+1,w)

theorem first_none_all {n cap : Nat} {f : Formula}
    (h : firstRefutation n f cap=none) : ∀ i≤cap,generate n i f=none := by
  induction cap with
  | zero =>
    intro i hi
    have eq : i=0 := by omega
    subst i
    cases e : generate n 0 f <;> simp_all [firstRefutation]
  | succ k ih =>
    intro i hi
    cases p : firstRefutation n f k with
    | some v => simp [firstRefutation,p] at h
    | none =>
      by_cases last : i=k+1
      · subst i
        cases e : generate n (k+1) f <;> simp_all [firstRefutation]
      · exact ih p i (by omega)

theorem first_spec {n cap : Nat} {f : Formula} {d : Nat} {w : Bits}
    (h : firstRefutation n f cap=some (d,w)) :
    d≤cap ∧ generate n d f=some w ∧
      ∀ i<d,generate n i f=none := by
  induction cap with
  | zero =>
    cases e : generate n 0 f with
    | none => simp [firstRefutation,e] at h
    | some m =>
      have eq := Option.some.inj (show some (0,m)=some (d,w) by simpa [firstRefutation,e] using h)
      rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
      exact ⟨Nat.le_refl _,e,fun i hi => False.elim (by omega)⟩
  | succ k ih =>
    cases e : firstRefutation n f k with
    | some p =>
      have eq : p=(d,w) := Option.some.inj (by simpa [firstRefutation,e] using h)
      subst p
      obtain ⟨le,g,no⟩ := ih e
      exact ⟨by omega,g,no⟩
    | none =>
      cases g : generate n (k+1) f with
      | none => simp [firstRefutation,e,g] at h
      | some m =>
        have eq := Option.some.inj (show some (k+1,m)=some (d,w) by simpa [firstRefutation,e,g] using h)
        rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
        refine ⟨Nat.le_refl _,g,?_⟩
        intro i hi
        exact first_none_all e i (by omega)

theorem first_none {n cap : Nat} {f : Formula} (h : firstRefutation n f cap=none) :
    generate n cap f=none := by
  cases cap with
  | zero =>
    cases e : generate n 0 f <;> simp_all [firstRefutation]
  | succ k =>
    cases e : firstRefutation n f k with
    | some p => simp [firstRefutation,e] at h
    | none => cases g : generate n (k+1) f <;> simp_all [firstRefutation]

theorem first_sound {n cap : Nat} {f : Formula} {d : Nat} {w : Bits}
    (h : firstRefutation n f cap=some (d,w)) :
    verify n d f w=true ∧ ¬ Satisfiable f :=
  ⟨generated_verified (first_spec h).2.1,generated_sound (first_spec h).2.1⟩

theorem adaptive_iff {n : Nat} {f : Formula} (bd : Bounded n f) :
    (∃ p,firstRefutation n f n=some p) ↔ ¬ Satisfiable f := by
  constructor
  · rintro ⟨⟨d,w⟩,h⟩
    exact (first_sound h).2
  · intro no
    cases e : firstRefutation n f n with
    | some p => exact ⟨p,rfl⟩
    | none =>
      obtain ⟨w,g,_⟩ := full_generate bd no
      rw [first_none e] at g
      contradiction

def clauseBound : Clause → Nat
  | [] => 0
  | l::ls => max (l.index+1) (clauseBound ls)

def variableBound : Formula → Nat
  | [] => 0
  | c::cs => max (clauseBound c) (variableBound cs)

theorem clause_bound (c : Clause) : ∀ l∈c,l.index<clauseBound c := by
  induction c with
  | nil => simp
  | cons l ls ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih x hm) (Nat.le_max_right _ _)

theorem variable_bound (f : Formula) : Bounded (variableBound f) f := by
  induction f with
  | nil => simp [Bounded]
  | cons c cs ih =>
    intro q hq l hl
    rcases List.mem_cons.mp hq with rfl|hm
    · exact Nat.lt_of_lt_of_le (clause_bound _ l hl) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih q hm l hl) (Nat.le_max_right _ _)

def adaptiveSAT (f : Formula) : Bool :=
  (firstRefutation (variableBound f) f (variableBound f)).isNone

theorem adaptive_sat (f : Formula) : adaptiveSAT f=true ↔ Satisfiable f := by
  cases e : firstRefutation (variableBound f) f (variableBound f) with
  | none =>
    simp [adaptiveSAT,e]
    apply Classical.byContradiction
    intro no
    obtain ⟨p,h⟩ := (adaptive_iff (variable_bound f)).mpr no
    rw [e] at h
    contradiction
  | some p =>
    have no := (adaptive_iff (variable_bound f)).mp ⟨p,e⟩
    simp [adaptiveSAT,e,no]

def oracle (x : Bits) : Bool :=
  match Decode.decodeFormula x with
  | none => false
  | some f => adaptiveSAT f

theorem oracle_correct : SelfReduction.CorrectOracle oracle := by
  intro f
  simp [oracle,Decode.decode_formulaCode,adaptive_sat]

def solveCNF (f : Formula) : Option Bits := (SelfReduction.extract oracle f).1

theorem solve_cnf_none (f : Formula) :
    solveCNF f=none ↔ ¬ Satisfiable f :=
  SelfReduction.extract_none_iff oracle_correct f

theorem solve_cnf_witness {f : Formula} {w : Bits} (h : solveCNF f=some w) :
    w.length=Residual.assignmentBound f ∧ check w f=true :=
  SelfReduction.extract_sound oracle_correct h

theorem solve_cnf_queries (f : Formula) :
    (SelfReduction.extract oracle f).2.length≤Residual.assignmentBound f+1 :=
  SelfReduction.extract_query_count oracle f

end PvsNP.CNF.BooleanPolynomial.Degree
