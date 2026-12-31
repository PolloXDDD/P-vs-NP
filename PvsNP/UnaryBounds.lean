import PvsNP.UnaryCanonical

/-! Structural bounds and an explicit family of products compressed
without a truth table or expansion into Boolean cylinders. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open DecisionDiagram.Branching.CoverTable.Signed (sum_const)
open BooleanPolynomial (Congruent)

theorem add_length (p : Int) (s t : Sum) :
    (add p s t).length≤s.length+t.length := by
  simpa [add] using compress_length p (s++t)

theorem raw_mul_length (p : Int) (s t : Sum) :
    (rawMul p s t).length=s.length*t.length := by
  simp [rawMul,List.length_flatMap,sum_const]

theorem mul_length (p : Int) (s t : Sum) :
    (mul p s t).length≤s.length*t.length := by
  unfold mul
  rw [←raw_mul_length p s t]
  exact compress_length p _

theorem lift_length (p : Int) (s : RankCube.Sum) : (lift p s).length≤s.length := by
  simpa [lift] using compress_length p (s.map (liftTerm p))

theorem one_length (p : Int) : (one p).length≤1 := compress_length p _

theorem condition_binary_length (p : Int) (x : Nat) (b : Bool) (c : Clause)
    (h : c.length≤2)
    (occ : (VariableElimination.has x false c || VariableElimination.has x true c)=true) :
    (conditionClause p x b c).length≤1 :=
  Nat.le_trans (lift_length p _) (RankCube.condition_binary_length p x b c h occ)

theorem branch_length (p : Int) (x : Nat) (b : Bool) (fs : List Factor) :
    (branch p x b fs).length≤(fs.map fun t => (condition p x b t).length).prod := by
  induction fs with
  | nil => exact one_length p
  | cons t ts ih =>
    simp only [branch,List.map_cons,List.prod_cons]
    split
    · simp
    · exact Nat.le_trans (mul_length p _ _) (Nat.mul_le_mul_left _ ih)

theorem branch_binary_length (p : Int) (x : Nat) (b : Bool) (fs : List Factor)
    (h : ∀ t∈fs,∃ c : Clause,t=.clause c ∧ c.length≤2 ∧ t.uses x=true) :
    (branch p x b fs).length≤1 := by
  apply Nat.le_trans (branch_length p x b fs)
  apply RankCube.product_lengths_le_one
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  obtain ⟨c,rfl,hc,hu⟩ := h t ht
  exact condition_binary_length p x b c hc hu

theorem first_binary_projection (p : Int) (x : Nat) (f : Formula)
    (h : ∀ c∈f,c.length≤2) : (project p x (bucket x (compile f))).length≤2 := by
  have pure : ∀ t∈bucket x (compile f),∃ c : Clause,t=.clause c ∧ c.length≤2 ∧ t.uses x=true := by
    intro t ht
    obtain ⟨hm,hu⟩ := List.mem_filter.mp ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact ⟨c,rfl,h c hc,hu⟩
  have b := add_length p (branch p x false (bucket x (compile f))) (branch p x true (bucket x (compile f)))
  have l := branch_binary_length p x false _ pure
  have r := branch_binary_length p x true _ pure
  unfold project
  omega

def unarySum (x : Nat) : Sum := [([],1),([posWeight x],1)]

theorem unary_pool_exact (p : Int) (hp : 2<p) (x : Nat) :
    compress p (unarySum x)=[([⟨x,1,2⟩],1)] := by
  have one : (1:Int)%p=1 := Int.emod_eq_of_lt (by decide) (by omega)
  have two : (2:Int)%p=2 := Int.emod_eq_of_lt (by decide) hp
  simp [compress,unarySum,compact,cleanTerm,clean,consolidate,addKey,live,blocked,
    zeroWeight,neutral,posWeight,one,compressLoop,mergeOnce,pull,tryPair,candidates,
    firstDiff,without,poolAt,poolWeight,atWeight,Weight.atBit,insert,reduced,two]

def unaryProduct (p : Int) : List Nat → Sum
  | [] => one p
  | x::xs => mul p (compress p (unarySum x)) (unaryProduct p xs)

theorem unary_product_single (p : Int) (hp : 2<p) (xs : List Nat) :
    (unaryProduct p xs).length≤1 := by
  induction xs with
  | nil => exact one_length p
  | cons x xs ih =>
    rw [unaryProduct]
    have h := mul_length p (compress p (unarySum x)) (unaryProduct p xs)
    rw [unary_pool_exact p hp x] at h ⊢
    simpa using Nat.le_trans h (by simpa using ih)

def unaryReference (xs : List Nat) (a : Assignment) : Int :=
  (xs.map fun i => if a i then (2:Int) else 1).prod

theorem unary_product_exact (p : Int) (hp : 2<p) (xs : List Nat) (a : Assignment) :
    Congruent p (value (unaryProduct p xs) a) (unaryReference xs a) := by
  induction xs with
  | nil => exact one_value p a
  | cons x xs ih =>
    rw [unaryProduct]
    have h : value (compress p (unarySum x)) a=(if a x then 2 else 1) := by
      rw [unary_pool_exact p hp x]
      simp [value,termValue,product,Weight.value,Weight.atBit]
    have e := (mul_value p (compress p (unarySum x)) (unaryProduct p xs) a).trans
      (BooleanPolynomial.congr_mul (show Congruent p (value (compress p (unarySum x)) a)
        (if a x then 2 else 1) by rw [h]; rfl) ih)
    exact e

end PvsNP.CNF.UnaryWeight
