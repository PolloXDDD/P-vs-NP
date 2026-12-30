import PvsNP.BooleanInterpolation

/-! A second evaluator of the multilinear extension, via the existing
signed clause-event transform. No coefficient expansion is required;
the number of selected-clause subsets can still be exponential. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching
open DecisionDiagram.Branching.CoverTable
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator indicator_and signed signed_congr signed_add signed_mul cancellation
    disjoint disjoint_union disjoint_zero collect_rect_length)

def weightedChoices (r : Row) (x : Int) (s : Bits) : Int :=
  (1-x)*indicator (disjoint (choice r false) s)+
    x*indicator (disjoint (choice r true) s)

def weightedProduct (rs : List Row) (xs : List Int) (s : Bits) : Int :=
  (List.zipWith (fun r x => weightedChoices r x s) rs xs).prod

theorem weighted_product_interp {m : Nat} {rs : List Row} {xs : List Int}
    (rect : Rectangular m rs) (len : xs.length=rs.length)
    {s : Bits} (sl : s.length=m) :
    weightedProduct rs xs s=
      interpolate xs (fun w => indicator (disjoint (collect m rs w) s)) := by
  induction rs generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      change 1=indicator (disjoint (List.replicate m false) s)
      rw [←sl,disjoint_zero]
      rfl
    | cons x xs => simp at len
  | cons r rs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have hr := rect r (by simp)
      have rt : Rectangular m rs := fun a ha => rect a (by simp [ha])
      have lt : xs.length=rs.length := by simpa using len
      have eq (b : Bool) :
          interpolate xs (fun w => indicator (disjoint (collect m (r::rs) (b::w)) s))=
            indicator (disjoint (choice r b) s)*weightedProduct rs xs s := by
        rw [ih rt lt,←interpolate_mul]
        apply interpolate_congr
        intro w _
        have a : (choice r b).length=s.length := by cases b <;> simp [choice,hr,sl]
        have c : (collect m rs w).length=s.length := by rw [collect_rect_length rt,sl]
        rw [collect,disjoint_union a c,indicator_and]
      change weightedChoices r x s*weightedProduct rs xs s=_
      rw [interpolate,eq false,eq true,weightedChoices,Int.add_mul]
      simp only [Int.mul_assoc]

theorem signed_interpolate_exchange (m : Nat) (xs : List Int) (f : Bits → Bits → Int) :
    signed m (fun s => interpolate xs (fun w => f s w))=
      interpolate xs (fun w => signed m (fun s => f s w)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [interpolate,signed_add,signed_mul,ih]

def weightedSigned (m : Nat) (rs : List Row) (xs : List Int) : Int :=
  signed m (weightedProduct rs xs)

theorem weighted_signed_exact {m : Nat} {rs : List Row} {xs : List Int}
    (rect : Rectangular m rs) (len : xs.length=rs.length) :
    weightedSigned m rs xs=interpolate xs (fun w => indicator (accepts m rs w)) := by
  unfold weightedSigned
  rw [signed_congr m (fun _ sl => weighted_product_interp rect len sl),
    signed_interpolate_exchange]
  apply interpolate_congr
  intro w _
  have h := cancellation (collect m rs w)
  rw [collect_rect_length rect w] at h
  exact h

theorem accepts_range {n : Nat} {f : Formula} {w : Bits}
    (h : Bounded n f) (len : w.length=n) :
    accepts f.length (compile f (List.range n)) w=formulaSat w f := by
  let a : Nat → Bool := InterfaceTable.decode (List.range n) w
  have enc : (List.range n).map a=w :=
    DecisionDiagram.encode_decode List.nodup_range (by simpa using len)
  have cv : Covers f (List.range n) := fun c hc l hl => List.mem_range.mpr (h c hc l hl)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    rw [←enc] at yes
    have sat := (accepts_assignment cv a).mp yes
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨l,hl,eq⟩ := sat c hc
    have e : w[l.index]?=some (a l.index) := by
      rw [←enc,List.getElem?_eq_getElem (by simpa using h c hc l hl)]
      simp
    exact List.any_eq_true.mpr ⟨l,hl,by simp [litSat,e,eq]⟩
  · intro yes
    rw [←enc]
    apply (accepts_assignment cv a).mpr
    intro c hc
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes c hc)
    have e : w[l.index]?=some (a l.index) := by
      rw [←enc,List.getElem?_eq_getElem (by simpa using h c hc l hl)]
      simp
    exact ⟨l,hl,by simpa [litSat,e] using eq⟩

theorem weighted_cnf_extension (xs : List Int) (f : Formula) (h : Bounded xs.length f) :
    weightedSigned f.length (compile f (List.range xs.length)) xs=
      evalAt xs (cnfPoly xs.length f) := by
  rw [weighted_signed_exact (compile_rectangular f _) (by simp [compile]),
    cnf_extension xs f h]
  exact interpolate_congr xs (fun w l => congrArg indicator (accepts_range h l))

/-- At the point with both formal choices having total weight 1, the
extension is still an exact weighted count, not an ordinary circuit
evaluation. Integer points may introduce signed values and cancellation. -/
theorem weighted_unsat_zero {f : Formula} (no : ¬ Satisfiable f) (xs : List Int)
    (h : Bounded xs.length f) :
    weightedSigned f.length (compile f (List.range xs.length)) xs=0 := by
  rw [weighted_cnf_extension xs f h]
  have z : normalize (cnfPoly xs.length f)=[] := by
    apply Classical.byContradiction
    intro n
    exact no ((polynomial_sat h).mp n)
  rw [←extension_normalize (fits_cnf xs.length f),z]
  rfl

end PvsNP.CNF.BooleanPolynomial
