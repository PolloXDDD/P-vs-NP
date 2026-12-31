import PvsNP.AffinePlan
import PvsNP.DecisionSimplify

/-! Decision-specific hybrid: restrict search to the independent
bits of a verified affine parameterization, with a bounded enumeration
budget and an exact fallback for general CNF. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words value)
open Residual (satisfies)

theorem read_satisfies {n : Nat} {f : Formula} {a : Nat → Bool}
    (h : BooleanPolynomial.Bounded n f) (m : satisfies a f) :
    satisfies (value (read n a)) f := by
  intro c hc
  obtain ⟨l,hl,eq⟩ := m c hc
  exact ⟨l,hl,(read_value n a (h c hc l hl)).trans eq⟩

def searchPlan (p : Plan) (f : Formula) : Bool :=
  (words p.freeCount).any fun w => test f (value (p.run w))

theorem search_plan_exact {cap n : Nat} {f : Formula} {p : Plan}
    (h : BooleanPolynomial.Bounded n f) (e : buildPlan n (extract cap n f)=some p) :
    searchPlan p f=true ↔ Satisfiable f := by
  unfold searchPlan
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,hw,yes⟩
    exact ⟨_,(test_exact _ _).mp yes⟩
  · rintro ⟨a,m⟩
    obtain ⟨w,wl,run⟩ := plan_covers (extract_bounded cap n f)
      (read_length n a) (extract_sound m) e
    refine ⟨w,by rw [←wl]; exact InterfaceTable.mem_words w,?_⟩
    rw [run]
    exact (test_exact _ _).mpr (read_satisfies h m)

def planSAT (cap budget n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (value (p.run [])) then true else
      if p.freeCount≤budget then searchPlan p f
      else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f

theorem plan_sat_correct {cap budget n : Nat} {f : Formula} (h : BooleanPolynomial.Bounded n f) :
    planSAT cap budget n f=true ↔ Satisfiable f := by
  unfold planSAT
  split
  next yes =>
    rcases Bool.or_eq_true_iff.mp yes with m | m
    · exact ⟨fun _ => ⟨_,(test_exact _ _).mp m⟩,fun _ => rfl⟩
    · exact ⟨fun _ => ⟨_,(test_exact _ _).mp m⟩,fun _ => rfl⟩
  next no =>
    cases e : buildPlan n (extract cap n f)
    · simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,m⟩
      exact plan_inconsistent (extract_bounded cap n f) (read_length n a) (extract_sound m) e
    · next p =>
      change (if test f (value (p.run [])) then true else
        if p.freeCount≤budget then searchPlan p f else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)=true ↔ Satisfiable f
      split
      next yes => exact ⟨fun _ => ⟨_,(test_exact _ _).mp yes⟩,fun _ => rfl⟩
      next no =>
        split
        · exact search_plan_exact h e
        · exact UnaryWeight.Compression.sat_correct _ h

/-- With an exact affine group cover, every generated assignment is
a CNF witness. In particular, no mixed search is necessary. -/
theorem full_plan_witness {cap n : Nat} {f : Formula} {p : Plan}
    (h : fullyAffine cap n f=true) (e : buildPlan n (extract cap n f)=some p) (w : Bits) :
    satisfies (value (p.run w)) f := by
  have q := plan_sound (extract_bounded cap n f) e
  apply full_affine_model h
  rw [read_roundtrip n _ ((p.run_length w).trans q.1)]
  exact q.2 w

def compactNames (f : Formula) : List Nat := (names f).eraseDups

def compactCNF (f : Formula) : Formula := rename (fun i => (compactNames f).idxOf i) f

theorem compact_inverse {f : Formula} {i : Nat} (h : i∈names f) :
    (compactNames f)[(compactNames f).idxOf i]?.getD 0=i := by
  have mem : i∈compactNames f := by simpa [compactNames] using h
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
  rfl

theorem compact_sat (f : Formula) : Satisfiable (compactCNF f) ↔ Satisfiable f :=
  ⟨rename_sound _ _,rename_complete _ (fun i => (compactNames f)[i]?.getD 0) _
    (fun _ h => compact_inverse h)⟩

theorem compact_bounded (f : Formula) : BooleanPolynomial.Bounded (compactNames f).length (compactCNF f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  change (compactNames f).idxOf k.index < (compactNames f).length
  apply List.idxOf_lt_length_iff.mpr
  simpa [compactNames] using names_mem hd hk

def decide (cap budget : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  planSAT cap budget (compactNames g).length (compactCNF g)

theorem decide_correct (cap budget : Nat) (f : Formula) :
    decide cap budget f=true ↔ Satisfiable f :=
  (plan_sat_correct (compact_bounded _)).trans
    ((compact_sat _).trans (DecisionSimplify.preprocess_sat f))

end PvsNP.CNF.Affine
