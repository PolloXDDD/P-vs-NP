import PvsNP.AffineFourierGreedyCost

/-! Measure list normalization in one pass with its exact comparison
counter, rather than rerunning previously consolidated suffixes. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly addTerm merge normalize)

def insertMeasured (t : Term) : Poly → Poly × Nat
  | [] => ([t],0)
  | u::us =>
    if u.1=t.1 then ((u.1,u.2+t.2)::us,1)
    else
      let (p,c) := insertMeasured t us
      (u::p,c+1)

theorem insert_measured_exact (t : Term) (p : Poly) :
    insertMeasured t p=(addTerm t p,insertChecks t p) := by
  induction p with
  | nil => rfl
  | cons u us ih =>
    unfold insertMeasured addTerm insertChecks
    by_cases e : u.1=t.1
    · simp [e]
    · simp [e,ih,Nat.add_comm]

def mergeMeasured : Poly → Poly × Nat
  | [] => ([],0)
  | t::ts =>
    let (p,c) := mergeMeasured ts
    let (q,d) := insertMeasured t p
    (q,c+d)

theorem merge_measured_exact (p : Poly) :
    mergeMeasured p=(merge p,mergeChecks p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    unfold mergeMeasured merge mergeChecks
    rw [ih]
    simp [insert_measured_exact]

def normalizeMeasured (p : Poly) : Poly × Nat :=
  let (q,c) := mergeMeasured p
  (q.filter fun t => t.2!=0,c)

theorem normalize_measured_exact (p : Poly) :
    normalizeMeasured p=(normalize p,mergeChecks p) := by
  unfold normalizeMeasured normalize
  rw [merge_measured_exact]

def measureFast (n : Nat) (outside : FormCNF) : ClauseTree → TreeMeasurement
  | .empty => measureTree n outside .empty
  | .leaf c => measureTree n outside (.leaf c)
  | .node l r =>
    let a := measureFast n (outside++r.flatten) l
    let b := measureFast n (outside++l.flatten) r
    let raw := rawMul a.state b.state
    let (u,k) := normalizeMeasured raw
    let p := prune (keep (suffixKernel n outside)) u
    ⟨p,⟨l.flatten++r.flatten,outside,p,raw.length,k⟩::(a.records++b.records)⟩

theorem measure_fast_exact (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    measureFast n outside t=measureTree n outside t := by
  induction t generalizing outside with
  | empty => rfl
  | leaf c => rfl
  | node l r il ir =>
    unfold measureFast measureTree
    rw [il,ir]
    dsimp only
    rw [normalize_measured_exact]

end PvsNP.CNF.Affine.Fourier
