import PvsNP.CNFRename

/-!
A verified Tseitin encoding for ordered Boolean circuits with constants,
unary and binary truth tables. Each new gate allocates one fresh wire.
This is a component of the intended bounded-computation-to-CNF transport.
-/
set_option autoImplicit false
namespace PvsNP.CircuitCNF
open CNF

abbrev Assignment := Nat → Bool

def Model (a : Assignment) (f : Formula) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.index = l.positive

theorem model_append (a : Assignment) (f g : Formula) :
    Model a (f++g) ↔ Model a f ∧ Model a g := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hf,hg⟩ c hc
    rcases List.mem_append.mp hc with h | h
    · exact hf c h
    · exact hg c h

/-- Abstract truth tables are finite (one, two, or four entries).
    They are not unbounded computation oracles. -/
inductive Gate where
  | constant (b : Bool)
  | unary (i : Nat) (f : Bool → Bool)
  | binary (i j : Nat) (f : Bool → Bool → Bool)

def Gate.eval (a : Assignment) : Gate → Bool
  | .constant b => b
  | .unary i f => f (a i)
  | .binary i j f => f (a i) (a j)

def Gate.valid (n : Nat) : Gate → Prop
  | .constant _ => True
  | .unary i _ => i < n
  | .binary i j _ => i < n ∧ j < n

theorem Gate.eval_agree (g : Gate) (n : Nat) (a b : Assignment)
    (valid : g.valid n) (h : ∀ i, i < n → a i = b i) :
    g.eval a = g.eval b := by
  cases g with
  | constant c => rfl
  | unary i f => exact congrArg f (h i valid)
  | binary i j f =>
    change f (a i) (a j) = f (b i) (b j)
    rw [h i valid.1,h j valid.2]

/-- For each input row, encode "if this is the input row, its output
    has the specified value". This is at most four clauses of width 3. -/
def gateFormula (n : Nat) : Gate → Formula
  | .constant b => [[⟨n,b⟩]]
  | .unary i f =>
    [[⟨i,true⟩,⟨n,f false⟩],[⟨i,false⟩,⟨n,f true⟩]]
  | .binary i j f =>
    [[⟨i,true⟩,⟨j,true⟩,⟨n,f false false⟩],
     [⟨i,true⟩,⟨j,false⟩,⟨n,f false true⟩],
     [⟨i,false⟩,⟨j,true⟩,⟨n,f true false⟩],
     [⟨i,false⟩,⟨j,false⟩,⟨n,f true true⟩]]

theorem gate_correct (a : Assignment) (n : Nat) (g : Gate) :
    Model a (gateFormula n g) ↔ a n = g.eval a := by
  cases g with
  | constant b => simp [Model,gateFormula,Gate.eval]
  | unary i f =>
    cases h : a i <;> simp [Model,gateFormula,Gate.eval,h]
  | binary i j f =>
    cases hi : a i <;> cases hj : a j <;> simp [Model,gateFormula,Gate.eval,hi,hj]

def write (a : Assignment) (n : Nat) (b : Bool) : Assignment :=
  fun i => if i = n then b else a i

def run (n : Nat) (a : Assignment) : List Gate → Assignment
  | [] => a
  | g :: gs => run (n+1) (write a n (g.eval a)) gs

def WellFormed (n : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.valid n ∧ WellFormed (n+1) gs

def constraints (n : Nat) : List Gate → Formula
  | [] => []
  | g :: gs => gateFormula n g ++ constraints (n+1) gs

theorem run_before (n : Nat) (a : Assignment) (gs : List Gate)
    (i : Nat) (h : i < n) : run n a gs i = a i := by
  induction gs generalizing n a with
  | nil => first | rfl | exact Nat.le_refl _
  | cons g gs ih =>
    rw [run,ih _ _ (by omega)]
    simp [write,show i ≠ n by omega]

/-- Evaluating any well-ordered circuit yields a model of every gate. -/
theorem run_models (n : Nat) (a : Assignment) (gs : List Gate)
    (h : WellFormed n gs) : Model (run n a gs) (constraints n gs) := by
  induction gs generalizing n a with
  | nil => simp [constraints,Model]
  | cons g gs ih =>
    have valid : g.valid n := h.1
    let b := write a n (g.eval a)
    change Model (run (n+1) b gs) (gateFormula n g ++ constraints (n+1) gs)
    rw [model_append,gate_correct]
    refine ⟨?_,ih (n+1) b h.2⟩
    have prior (i : Nat) (hi : i < n) : run (n+1) b gs i = a i := by
      rw [run_before _ _ _ _ (by omega)]
      simp [b,write,show i ≠ n by omega]
    rw [g.eval_agree n _ a valid prior,run_before _ _ _ _ (by omega)]
    simp [b,write]

/-- A model of the local constraints is a fixed point of circuit evaluation.
    This proves soundness without any acyclicity assumption on references. -/
theorem model_run (n : Nat) (a : Assignment) (gs : List Gate)
    (h : Model a (constraints n gs)) : run n a gs = a := by
  induction gs generalizing n with
  | nil => first | rfl | exact Nat.le_refl _
  | cons g gs ih =>
    obtain ⟨hg,ht⟩ := (model_append _ _ _).mp h
    have eq := (gate_correct a n g).mp hg
    have wr : write a n (g.eval a) = a := by
      funext i
      by_cases he : i = n
      · subst i; simp [write,eq]
      · simp [write,he]
    rw [run,wr]
    exact ih _ ht

/-- All evaluated wires depend only on the input prefix, regardless of
    the initial values supplied at future gate indices. -/
theorem run_agree (n : Nat) (a b : Assignment) (gs : List Gate)
    (wf : WellFormed n gs) (eq : ∀ i, i < n → a i = b i) :
    ∀ i, i < n+gs.length → run n a gs i = run n b gs i := by
  induction gs generalizing n a b with
  | nil => simpa [run] using eq
  | cons g gs ih =>
    have gate := g.eval_agree n a b wf.1 eq
    intro i hi
    rw [run,run]
    apply ih _ _ _ wf.2
    · intro j hj
      by_cases he : j = n
      · subst j; simp [write,gate]
      · simp [write,he,eq j (by omega)]
    · simp at hi
      omega

def circuitFormula (n : Nat) (gs : List Gate) (out : Nat) : Formula :=
  constraints n gs ++ [[⟨out,true⟩]]

theorem compile_correct (n : Nat) (gs : List Gate) (out : Nat)
    (wf : WellFormed n gs) :
    Satisfiable (circuitFormula n gs out) ↔
      ∃ a : Assignment, run n a gs out = true := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨hg,ho⟩ := (model_append a _ _).mp h
    refine ⟨a,?_⟩
    rw [model_run n a gs hg]
    simpa [Model] using ho
  · rintro ⟨a,h⟩
    refine ⟨run n a gs,(model_append _ _ _).mpr ⟨run_models _ _ _ wf,?_⟩⟩
    simpa [Model] using h

/-- Only n input bits need to be chosen; all higher bits may start false. -/
theorem compile_inputs (n : Nat) (gs : List Gate) (out : Nat)
    (wf : WellFormed n gs) (ho : out < n+gs.length) :
    Satisfiable (circuitFormula n gs out) ↔
      ∃ a : Assignment, (∀ i, n ≤ i → a i = false) ∧ run n a gs out = true := by
  rw [compile_correct n gs out wf]
  constructor
  · rintro ⟨a,h⟩
    let b : Assignment := fun i => if i < n then a i else false
    refine ⟨b,fun i hi => by simp [b,show ¬ i < n by omega],?_⟩
    rw [run_agree n b a gs wf (fun i hi => by simp [b,hi]) out ho]
    exact h
  · rintro ⟨a,_,h⟩; exact ⟨a,h⟩

theorem gate_clause_count (n : Nat) (g : Gate) :
    (gateFormula n g).length ≤ 4 := by cases g <;> simp [gateFormula]

theorem gate_literal_count (n : Nat) (g : Gate) :
    literalCount (gateFormula n g) ≤ 12 := by cases g <;> simp [gateFormula,literalCount]

theorem gate_width (n : Nat) (g : Gate) (c : Clause)
    (h : c ∈ gateFormula n g) : c.length ≤ 3 := by
  cases g <;> simp [gateFormula] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> simp

theorem constraints_clauses (n : Nat) (gs : List Gate) :
    (constraints n gs).length ≤ 4*gs.length := by
  induction gs generalizing n with
  | nil => first | rfl | exact Nat.le_refl _
  | cons g gs ih =>
    simp only [constraints,List.length_append,List.length_cons]
    have h := gate_clause_count n g
    have t := ih (n+1)
    omega

theorem constraints_literals (n : Nat) (gs : List Gate) :
    literalCount (constraints n gs) ≤ 12*gs.length := by
  induction gs generalizing n with
  | nil => first | rfl | exact Nat.le_refl _
  | cons g gs ih =>
    simp only [constraints,literalCount,List.flatten_append,List.length_append,List.length_cons]
    have h := gate_literal_count n g
    have t := ih (n+1)
    change (gateFormula n g).flatten.length ≤ 12 at h
    change (constraints (n+1) gs).flatten.length ≤ 12*gs.length at t
    omega

theorem circuit_clauses (n : Nat) (gs : List Gate) (out : Nat) :
    (circuitFormula n gs out).length ≤ 4*gs.length+1 := by
  simp [circuitFormula,constraints_clauses]

theorem circuit_literals (n : Nat) (gs : List Gate) (out : Nat) :
    literalCount (circuitFormula n gs out) ≤ 12*gs.length+1 := by
  have h := constraints_literals n gs
  change (constraints n gs).flatten.length ≤ 12*gs.length at h
  simp only [circuitFormula,literalCount,List.flatten_append,List.length_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,List.length_nil]
  omega

theorem circuit_width (n : Nat) (gs : List Gate) (out : Nat) (c : Clause)
    (h : c ∈ circuitFormula n gs out) : c.length ≤ 3 := by
  induction gs generalizing n with
  | nil => simp [circuitFormula,constraints] at h; subst c; simp
  | cons g gs ih =>
    simp only [circuitFormula,constraints,List.append_assoc,List.mem_append] at h
    rcases h with h | h | h
    · exact gate_width _ _ _ h
    · exact ih (n+1) (List.mem_append_left _ h)
    · exact ih (n+1) (List.mem_append_right _ h)

theorem compile_to_verified_sat (n : Nat) (gs : List Gate) (out : Nat)
    (wf : WellFormed n gs) :
    LanguageOfCNF (denseCode (circuitFormula n gs out)) ↔
      ∃ a : Assignment, run n a gs out = true :=
  (denseCode_correct _).trans (compile_correct _ _ _ wf)

/-- The circuit-to-bit-language output grows quadratically in the gate
    count, even if the external wire names are numerically enormous. -/
theorem compiled_code_size (n : Nat) (gs : List Gate) (out : Nat) :
    (denseCode (circuitFormula n gs out)).length ≤
      (2*(12*gs.length+1)+4)*(12*gs.length+1)+(4*gs.length+1) := by
  have hl := circuit_literals n gs out
  have hc := circuit_clauses n gs out
  have h := denseCode_size (circuitFormula n gs out)
  have hp := Nat.mul_le_mul
    (show 2*literalCount (circuitFormula n gs out)+4 ≤ 2*(12*gs.length+1)+4 by omega) hl
  omega

/-- A concrete bounded accepting run of the existing SAT verifier is
    equivalent to a satisfying input for the ordered circuit. -/
theorem compile_to_machine (n : Nat) (gs : List Gate) (out : Nat)
    (wf : WellFormed n gs) :
    (∃ a : Assignment, run n a gs out = true) ↔
      ∃ w : Bits, w.length = literalCount (circuitFormula n gs out) ∧
        verifier.eval (denseCode (circuitFormula n gs out)) w
          ((denseCode (circuitFormula n gs out)).length+1) = some true :=
  (compile_correct _ _ _ wf).symm.trans (dense_verifier_iff _)

private def demo : List Gate :=
  [.binary 0 1 (· && ·),.unary 2 (! ·),.binary 0 3 (· || ·)]

#guard run 2 (fun _ => false) demo 4 == true
#guard run 2 (fun _ => true) demo 4 == true
#guard (circuitFormula 2 demo 4).length == 11
#guard literalCount (circuitFormula 2 demo 4) == 29

end PvsNP.CircuitCNF
