import PvsNP.BooleanClosureReplay

/-! A proof-producing wrapper around the exact algebraic closure.
Every retained independent candidate receives a real prior-row
reference. Expected polynomials are compared by all bounded-degree
coefficients, not by list order. The finished certificate is checked
with the original independently defined numbered verifier. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

structure Trace where
  steps : List Step
  rows : List Poly
  entries : List Entry
  deriving Repr

def Trace.polys (t : Trace) : List Poly := t.entries.map Prod.snd

def emptyTrace : Trace := ⟨[],[],[]⟩

def memberPoly (n d : Nat) (t : Trace) (p : Poly) : Bool :=
  member (basis n d).length (vectors n d t.polys) (coefficients (basis n d) p)

/-- Retain only independent rows, replaying their derivation before
adding the reference. Invalid references, caps or coefficients fail
rather than becoming new axioms. -/
def record (n d : Nat) (f : Formula) (t : Trace) (p : Poly)
    (ss : List Step) (i : Nat) : Option Trace :=
  if memberPoly n d t p then some t else do
    let out ← replay n d f ss t.rows
    let q ← out[i]?
    if degreeOK n d p && degreeOK n d q &&
      coefficients (basis n d) p == coefficients (basis n d) q then
      some ⟨t.steps++ss,out,(i,p)::t.entries⟩
    else none

def inputTrace (n d : Nat) (f : Formula) :
    List (Clause × Nat) → Trace → Option Trace
  | [],t => some t
  | (c,i)::cs,t => do
    let u ← if (InterfaceTable.clauseScope c).length≤d then
      record n d f t (reduce (clauseFalse n c)) [.input i] t.rows.length
      else some t
    inputTrace n d f cs u

def deriveMask (n d : Nat) (f : Formula) (es : List Entry) (l : Literal)
    (w : Bits) (t : Trace) : Option Trace :=
  let p := product n (combo w (es.map Prod.snd)) l
  let fallback := (es.head?.map Prod.fst).getD 0
  let (ss,i) := realize t.rows.length fallback es w
  record n d f t p (ss++[.multiply i l]) (t.rows.length+ss.length)

def deriveMasks (n d : Nat) (f : Formula) (es : List Entry) (l : Literal) :
    List Bits → Trace → Option Trace
  | [],t => some t
  | w::ws,t => do
    let u ← deriveMask n d f es l w t
    deriveMasks n d f es l ws u

def deriveLiterals (n d : Nat) (f : Formula) (es : List Entry) :
    List Literal → Trace → Option Trace
  | [],t => some t
  | l::ls,t => do
    let u ← deriveMasks n d f es l (legalMasks n d (es.map Prod.snd) l) t
    deriveLiterals n d f es ls u

/-- A round uses the same snapshot of the basis for all
multipliers. References to that snapshot remain valid because replay
only appends rows. -/
def traceRound (n d : Nat) (f : Formula) (t : Trace) : Option Trace :=
  deriveLiterals n d f t.entries (literals n) t

def traceSaturate (n d : Nat) (f : Formula) : Nat → Trace → Option Trace
  | 0,t => some t
  | k+1,t => do
    let u ← traceRound n d f t
    if t.entries.length=u.entries.length then some t
    else traceSaturate n d f k u

def traceFinal (n d : Nat) (f : Formula) : Option Trace := do
  let t ← inputTrace n d f f.zipIdx emptyTrace
  traceSaturate n d f ((basis n d).length+1) t

def finalMask (n d : Nat) (t : Trace) : Option Bits :=
  Affine.solve t.entries.length
    (targetColumns (basis n d).length (vectors n d t.polys)
      (coefficients (basis n d) (constant n 1)))

def finish (n d : Nat) (f : Formula) (t : Trace) : Option (List Step) := do
  let w ← finalMask n d t
  let e ← t.entries.head?
  let (ss,i) := realize t.rows.length e.1 t.entries w
  -- Force a final reduction of the chosen row by adding a replayed zero.
  let fresh := t.rows.length+ss.length
  let proof := t.steps++ss++[.add i i,.add i fresh]
  if Calculus.verify n d f proof then some proof else none

def exportProof (n d : Nat) (f : Formula) : Option (List Step) := do
  if Refutation.boundedCheck n f then
    let t ← traceFinal n d f
    finish n d f t
  else none

theorem finish_verified {n d : Nat} {f : Formula} {t : Trace} {ss : List Step}
    (h : finish n d f t=some ss) : Calculus.verify n d f ss=true := by
  unfold finish at h
  cases m : finalMask n d t with
  | none => simp [m] at h
  | some w =>
    cases e : t.entries.head? with
    | none => simp [m,e] at h
    | some r =>
      cases c : realize t.rows.length r.1 t.entries w with
      | mk proof i =>
        simp [m,e,c] at h
        rw [←h.2]
        exact h.1

theorem export_verified {n d : Nat} {f : Formula} {ss : List Step}
    (h : exportProof n d f=some ss) : Calculus.verify n d f ss=true := by
  unfold exportProof at h
  split at h
  next =>
    cases e : traceFinal n d f with
    | none => simp [e] at h
    | some t =>
      exact finish_verified (by simpa [e] using h : finish n d f t=some ss)
  next => contradiction

theorem export_sound {n d : Nat} {f : Formula} {ss : List Step}
    (h : exportProof n d f=some ss) : ¬ Satisfiable f :=
  Calculus.verify_sound (export_verified h)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
