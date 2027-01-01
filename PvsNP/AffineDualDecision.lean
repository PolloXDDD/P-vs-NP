import PvsNP.AffineDualGrid

/-! One elimination pass returns either a primal assignment or a
dual provenance certificate. The CNF controller checks any primal
assignment against the original CNF and never mistakes absence of
an affine conflict for a general SAT decision. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Dual

inductive Answer where
  | witness : Bits → Answer
  | conflict : Bits → Answer
  deriving Repr

def Answer.primal : Answer → Option Bits
  | .witness w => some w
  | .conflict _ => none

def Answer.dual : Answer → Option Bits
  | .witness _ => none
  | .conflict w => some w

def combined : Nat → List Tagged → Answer
  | 0,ts =>
    match ts.find? (fun t => t.eqn.2) with
    | none => .witness []
    | some t => .conflict t.mask
  | n+1,ts =>
    let p := pivot ts
    match combined n (reduceTagged ts p) with
    | .conflict w => .conflict w
    | .witness w =>
      match p with
      | none => .witness (false::w)
      | some t => .witness (Bool.xor t.eqn.2 (dot t.eqn.1.tail w)::w)

theorem combined_dual (n : Nat) (ts : List Tagged) :
    (combined n ts).dual=descend n ts := by
  induction n generalizing ts with
  | zero =>
    cases h : ts.find? (fun t => t.eqn.2) <;> simp [combined,descend,h,Answer.dual]
  | succ n ih =>
    have eq := ih (reduceTagged ts (pivot ts))
    cases e : combined n (reduceTagged ts (pivot ts)) with
    | conflict w => simpa [combined,descend,e,Answer.dual] using eq
    | witness w =>
      simp only [combined,descend,e]
      rw [e] at eq
      cases p : pivot ts <;> simpa [p,Answer.dual] using eq

theorem combined_primal (n : Nat) (ts : List Tagged) :
    (combined n ts).primal=solve n (ts.map Tagged.eqn) := by
  induction n generalizing ts with
  | zero =>
    cases h : ts.find? (fun t => t.eqn.2) with
    | none =>
      have yes : (ts.map Tagged.eqn).all (fun r => !r.2)=true := by
        apply List.all_eq_true.mpr
        intro r hr
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        simpa using List.find?_eq_none.mp h t ht
      simp [combined,solve,h,Answer.primal,yes]
    | some t =>
      have no : (ts.map Tagged.eqn).all (fun r => !r.2)=false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have z := List.all_eq_true.mp yes t.eqn (List.mem_map.mpr ⟨t,List.mem_of_find?_eq_some h,rfl⟩)
        simp [List.find?_some h] at z
      simp [combined,solve,h,Answer.primal,no]
  | succ n ih =>
    simp only [combined,solve]
    rw [←pivot_projection,←reduce_projection]
    rw [←ih]
    cases e : combined n (reduceTagged ts (pivot ts)) <;>
      cases p : pivot ts <;> simp [Answer.primal]

def solveCertified (n : Nat) (rs : System) : Answer := combined n (init rs)

theorem certified_primal (n : Nat) (rs : System) :
    (solveCertified n rs).primal=solve n rs := by
  rw [solveCertified,combined_primal,init_projection]

theorem certified_dual (n : Nat) (rs : System) :
    (solveCertified n rs).dual=generate n rs := by
  rw [solveCertified,combined_dual,generate]

end PvsNP.CNF.Affine.Dual

namespace PvsNP.CNF.ResolutionWidth.ParityCert
open ParityProjection (value)

inductive Outcome where
  | sat : Bits → Outcome
  | unsat : List Claim → Outcome
  | unknown : Outcome
  deriving Repr

def decidePartial (cap m : Nat) (f : Formula) : Outcome :=
  let rs := extractClaims cap m f
  match Affine.Dual.solveCertified m (matrix m rs) with
  | .conflict mask => .unsat (Affine.Dual.pick rs mask)
  | .witness w => if Affine.test f (value w) then .sat w else .unknown

theorem sat_correct {cap m : Nat} {f : Formula} {w : Bits}
    (h : decidePartial cap m f=.sat w) :
    w.length=m ∧ Residual.satisfies (value w) f := by
  unfold decidePartial at h
  cases e : Affine.Dual.solveCertified m (matrix m (extractClaims cap m f)) with
  | conflict mask => simp [e] at h
  | witness a =>
    simp only [e] at h
    split at h
    next ok =>
      have eq : a=w := Outcome.sat.inj h
      subst w
      have primal := Affine.Dual.certified_primal m (matrix m (extractClaims cap m f))
      rw [e] at primal
      exact ⟨(Affine.solve_sound (matrix_bounded m _) primal.symm).1,(Affine.test_exact _ _).mp ok⟩
    next => contradiction

theorem unsat_certificate {cap m : Nat} {f : Formula} {rs : List Claim}
    (h : decidePartial cap m f=.unsat rs) : verifyDerived cap m f rs=true ∧ rs.length≤2*f.length := by
  unfold decidePartial at h
  cases e : Affine.Dual.solveCertified m (matrix m (extractClaims cap m f)) with
  | conflict mask =>
    simp [e] at h
    have dual := Affine.Dual.certified_dual m (matrix m (extractClaims cap m f))
    rw [e] at dual
    have g : generateDerived cap m f=some rs := by
      change (Affine.Dual.generate m (matrix m (extractClaims cap m f))).map (Affine.Dual.pick (extractClaims cap m f))=some rs
      rw [←dual]
      simp [Affine.Dual.Answer.dual,h]
    exact generated_derived g
  | witness a =>
    simp only [e] at h
    split at h <;> contradiction

theorem unsat_correct {cap m : Nat} {f : Formula} {rs : List Claim}
    (h : decidePartial cap m f=.unsat rs) : ¬ Satisfiable f :=
  derived_sound (unsat_certificate h).1

theorem unknown_fully_affine {cap m : Nat} {f : Formula} (ha : Affine.fullyAffine cap m f=true) :
    decidePartial cap m f≠.unknown := by
  intro h
  unfold decidePartial at h
  cases e : Affine.Dual.solveCertified m (matrix m (extractClaims cap m f)) with
  | conflict mask => simp [e] at h
  | witness a =>
    have primal := Affine.Dual.certified_primal m (matrix m (extractClaims cap m f))
    rw [e,extract_matrix] at primal
    have model := Affine.affine_witness ha primal.symm
    simp [e,(Affine.test_exact _ _).mpr model] at h

theorem unknown_parity {cap m : Nat} {rs : List Claim}
    (capOK : ∀ r∈rs,(scope m r).length≤cap) :
    decidePartial cap m (formula m rs)≠.unknown := by
  intro h
  unfold decidePartial at h
  cases e : Affine.Dual.solveCertified m (matrix m (extractClaims cap m (formula m rs))) with
  | conflict mask => simp [e] at h
  | witness a =>
    have primal := Affine.Dual.certified_primal m (matrix m (extractClaims cap m (formula m rs)))
    rw [e,extract_matrix] at primal
    obtain ⟨len,model⟩ := Affine.solve_sound (Affine.extract_bounded cap m _) primal.symm
    have hmodel : Affine.Model (Affine.extract cap m (formula m rs)) (Affine.read m (value a)) := by
      simpa [Affine.read_roundtrip m a len] using model
    have ok := (Affine.test_exact _ _).mpr (extracted_formula_model capOK hmodel)
    simp [e,ok] at h

end PvsNP.CNF.ResolutionWidth.ParityCert
