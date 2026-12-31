import PvsNP.AffineFourierFiberSolve

/-! SAT-only conditional search may stop at the first feasible
fiber; if its left side is inconsistent the right side need not
be solved. The exact-count solver remains available separately. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def fiberWitness (triple : Bool) (p : Plan) (w : Bits) (f g : FormCNF) : Option Bits := do
  let a := fiberFormula p w f
  let b := fiberFormula p w g
  let x ← (solveFiberSide triple p.freeCount a).witness
  let y ← (solveFiberSide triple p.freeCount b).witness
  let v ← mergeWitness p.freeCount a b x y
  return decodePair p w v

theorem fiber_witness_exact (triple : Bool) (p : Plan) (w : Bits) (f g : FormCNF) :
    fiberWitness triple p w f g=(fiberResult triple p w f g).witness := by
  simp only [fiberWitness,fiberResult,combineIndependent]
  cases (solveFiberSide triple p.freeCount (fiberFormula p w f)).witness <;>
    cases (solveFiberSide triple p.freeCount (fiberFormula p w g)).witness <;> simp
  rename_i x y
  cases mergeWitness p.freeCount (fiberFormula p w f) (fiberFormula p w g) x y <;> rfl

def scanFiberWitness (triple : Bool) (p : Plan) (f g : FormCNF) : List Bits → Option Bits
  | [] => none
  | w::ws => match fiberWitness triple p w f g with
    | none => scanFiberWitness triple p f g ws
    | some a => some a

theorem scan_fiber_exact (triple : Bool) (p : Plan) (f g : FormCNF) (ws : List Bits) :
    scanFiberWitness triple p f g ws=(solveFibers triple p f g ws).witness := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [scanFiberWitness,fiber_witness_exact,solveFibers,addFiber,firstWitness]
    cases (fiberResult triple p w f g).witness <;> simp [ih]

def conditionalWitness (triple : Bool) (n : Nat) (f g : FormCNF) : Option Bits :=
  match fiberPlan n f g with
  | none => (quotientSolve triple n (f++g)).witness
  | some p => scanFiberWitness triple p f g (words (pivotCount p))

theorem conditional_witness_exact (triple : Bool) (n : Nat) (f g : FormCNF) :
    conditionalWitness triple n f g=(conditionalSolve triple n f g).witness := by
  unfold conditionalWitness conditionalSolve
  cases fiberPlan n f g with
  | none => rfl
  | some p => exact scan_fiber_exact triple p f g _

theorem conditional_witness_sound {n : Nat} {f g : FormCNF} {w : Bits}
    (hf : FormBounded n f) (hg : FormBounded n g) (triple : Bool)
    (e : conditionalWitness triple n f g=some w) :
    w.length=n ∧ testForms (f++g) w=true := by
  rw [conditional_witness_exact] at e
  obtain ⟨len,_,yes⟩ := (conditional_solve_correct hf hg triple).2.1 w e
  exact ⟨len,yes⟩

theorem conditional_witness_none {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (triple : Bool) :
    conditionalWitness triple n f g=none ↔ countForms n [] (f++g)=0 := by
  rw [conditional_witness_exact]
  have h := conditional_solve_correct hf hg triple
  rw [h.2.2,h.1]

def witnessScans (triple : Bool) (p : Plan) (f g : FormCNF) : List Bits → Nat
  | [] => 0
  | w::ws => 1+match fiberWitness triple p w f g with
    | none => witnessScans triple p f g ws
    | some _ => 0

theorem witness_scans_bound (triple : Bool) (p : Plan) (f g : FormCNF) (ws : List Bits) :
    witnessScans triple p f g ws≤ws.length := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [witnessScans,List.length_cons]
    cases fiberWitness triple p w f g <;> simp <;> omega

end PvsNP.CNF.Affine.Fourier
