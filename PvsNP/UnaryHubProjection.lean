import PvsNP.UnaryAdaptive

/-! The connected ternary hub family admits a two-term weighted
representation of its exact modular residual after eliminating
all private variables and then the hub. The Boolean cylinder
distributive expansion of its nonconstant branch has 2^n terms
before consolidation. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open ResidueTable (sumVars sum_vars_pointwise)
open VariableElimination (override)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open BooleanPolynomial (Congruent congr_add)

def privateOrder (ps : List Pair) : List Nat := ps.map Prod.fst
def guardOrder (ps : List Pair) : List Nat := ps.map Prod.snd

theorem private_in_pair {ps : List Pair} {x : Nat} (h : x∈privateOrder ps) : x∈pairOrder ps := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨q,hq,by simp⟩

theorem guard_in_pair {ps : List Pair} {x : Nat} (h : x∈guardOrder ps) : x∈pairOrder ps := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨q,hq,by simp⟩

def guardWeight (h y : Nat) (a : Assignment) : Int := if a h || a y then 2 else 1

def guardProduct (h : Nat) (ps : List Pair) (a : Assignment) : Int :=
  (ps.map (fun q => guardWeight h q.2 a)).prod

theorem private_sum_one (h : Nat) (q : Pair) (ps : List Pair)
    (h1 : q.1≠h) (h2 : q.1≠q.2) (no : q.1∉pairOrder ps) (a : Assignment) :
    sumVars [q.1] (pairProduct h (q::ps)) a=pairProduct h ps a*guardWeight h q.2 a := by
  simp only [sumVars,pairProduct]
  rw [pair_product_absent h1 no a false,pair_product_absent h1 no a true]
  cases b : a h <;> cases c : a q.2 <;>
    simp [override,Ne.symm h1,Ne.symm h2,b,c,indicator,guardWeight] <;> omega

theorem private_projection (h : Nat) (ps : List Pair) (nd : (h::pairOrder ps).Nodup)
    (a : Assignment) :
    sumVars (privateOrder ps) (pairProduct h ps) a=guardProduct h ps a := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change (h::q.1::q.2::pairOrder ps).Nodup at nd
    obtain ⟨hno,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨qno,rest⟩ := List.nodup_cons.mp rest
    obtain ⟨yno,tail⟩ := List.nodup_cons.mp rest
    have nh1 : q.1≠h := fun e => hno (e ▸ List.mem_cons_self ..)
    have apart : q.1≠q.2 := fun e => qno (e ▸ List.mem_cons_self ..)
    have no1 : q.1∉pairOrder ps := fun e => qno (List.mem_cons_of_mem _ e)
    have htail : h∉pairOrder ps := fun e => hno (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
    have nd' : (h::pairOrder ps).Nodup := List.nodup_cons.mpr ⟨htail,tail⟩
    change sumVars ([q.1]++privateOrder ps) (pairProduct h (q::ps)) a=_
    rw [sum_vars_append,sum_vars_pointwise _ (private_sum_one h q ps nh1 apart no1)]
    rw [sum_mul_outside]
    · rw [ih nd']
      simp [guardProduct,Int.mul_comm]
    · intro x hx b v
      have h1 : h≠x := fun e => htail (e.symm ▸ private_in_pair hx)
      have h2 : q.2≠x := fun e => yno (e.symm ▸ private_in_pair hx)
      simp [guardWeight,override,h1,h2]

theorem guard_false_product (h : Nat) (ps : List Pair)
    (no : h∉guardOrder ps) (a : Assignment) :
    guardProduct h ps (override a h false)=unaryReference (guardOrder ps) a := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    have e : h≠q.2 ∧ h∉guardOrder ps := by simpa [guardOrder] using no
    change guardWeight h q.2 (override a h false)*guardProduct h ps (override a h false)=
      (if a q.2 then 2 else 1)*unaryReference (guardOrder ps) a
    rw [ih e.2]
    simp [guardWeight,override,Ne.symm e.1]

theorem guard_true_product (h : Nat) (ps : List Pair) (a : Assignment) :
    guardProduct h ps (override a h true)=(2:Int)^ps.length := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change guardWeight h q.2 (override a h true)*guardProduct h ps (override a h true)=_
    rw [ih,List.length_cons,Int.pow_succ]
    simp [guardWeight,override,Int.mul_comm]

theorem private_hub_projection (h : Nat) (ps : List Pair) (nd : (h::pairOrder ps).Nodup)
    (a : Assignment) :
    sumVars (privateOrder ps++[h]) (pairProduct h ps) a=
      unaryReference (guardOrder ps) a+(2:Int)^ps.length := by
  rw [sum_vars_append,sum_vars_pointwise _ (private_projection h ps nd)]
  change guardProduct h ps (override a h false)+guardProduct h ps (override a h true)=_
  have no : h∉guardOrder ps := fun e => (List.nodup_cons.mp nd).1 (guard_in_pair e)
  rw [guard_false_product h ps no,guard_true_product]

def hubResidual (p : Int) (ps : List Pair) : Sum :=
  add p (unaryProduct p (guardOrder ps)) [([], (2:Int)^ps.length%p)]

theorem hub_residual_two (p : Int) (hp : 2<p) (ps : List Pair) :
    (hubResidual p ps).length≤2 := by
  have a := add_length p (unaryProduct p (guardOrder ps)) [([], (2:Int)^ps.length%p)]
  have b := unary_product_single p hp (guardOrder ps)
  unfold hubResidual
  simp only [List.length_cons,List.length_nil] at a
  omega

theorem hub_residual_exact (p : Int) (hp : 2<p) (h : Nat) (ps : List Pair)
    (nd : (h::pairOrder ps).Nodup) (a : Assignment) :
    Congruent p (value (hubResidual p ps) a)
      (sumVars (privateOrder ps++[h]) (pairProduct h ps) a) := by
  rw [private_hub_projection h ps nd]
  have e : Congruent p (value [([], (2:Int)^ps.length%p)] a) ((2:Int)^ps.length) := by
    simp [value,termValue,product,Congruent]
  exact (add_value p _ _ a).trans (congr_add (unary_product_exact p hp (guardOrder ps) a) e)

/-- A direct comparison for the branch product. Distributing the
two Boolean cylinder terms at each variable constructs 2^n raw terms. -/
def cubeRawProduct (p : Int) : List Nat → RankCube.Sum
  | [] => [(RankCube.unit,1)]
  | x::xs => RankCube.rawMul p [(RankCube.unit,1),(⟨[x],[]⟩,1)] (cubeRawProduct p xs)

theorem cube_raw_length (p : Int) (xs : List Nat) :
    (cubeRawProduct p xs).length=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cubeRawProduct,RankCube.raw_mul_length,ih]
    change 2*2^xs.length=2^(xs.length+1)
    rw [Nat.pow_succ,Nat.mul_comm]

theorem hub_branch_compression (p : Int) (hp : 2<p) (xs : List Nat) :
    (unaryProduct p xs).length≤1 ∧ (cubeRawProduct p xs).length=2^xs.length :=
  ⟨unary_product_single p hp xs,cube_raw_length p xs⟩

theorem cube_raw_value (p : Int) (xs : List Nat) (a : Assignment) :
    Congruent p (RankCube.value (cubeRawProduct p xs) a) (unaryReference xs a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let t : RankCube.Sum := [(RankCube.unit,1),(⟨[x],[]⟩,1)]
    have v : RankCube.value t a=(if a x then 2 else 1) := by
      unfold t
      cases b : a x <;> simp [RankCube.value,RankCube.eval,RankCube.accepts,RankCube.unit,indicator,b]
    have e := (RankCube.raw_mul_value p t (cubeRawProduct p xs) a).trans
      (BooleanPolynomial.congr_mul (show Congruent p (RankCube.value t a)
        (if a x then 2 else 1) by rw [v]; rfl) ih)
    exact e

theorem hub_branch_same_value (p : Int) (hp : 2<p) (xs : List Nat) (a : Assignment) :
    Congruent p (value (unaryProduct p xs) a) (RankCube.value (cubeRawProduct p xs) a) :=
  (unary_product_exact p hp xs a).trans (cube_raw_value p xs a).symm

theorem private_order_hub (n : Nat) : privateOrder (hubPairs n)=List.range n := by
  simp [privateOrder,hubPairs,List.map_map,Function.comp_def]

/-- The actual natural-order prefix residual on the connected family
has an explicit two-term weighted representation for every n and p>2.
The theorem does not assume a bound on future arbitrary projections. -/
theorem hub_prefix_two_rep (p : Int) (hp : 2<p) (n : Nat) :
    ∃ s : Sum,s.length≤2 ∧ ∀ a : Assignment,
      Congruent p (factorProduct (eliminate p (List.range (n+1)) (compile (hubFormula n))) a)
        (value s a) := by
  refine ⟨hubResidual p (hubPairs n),hub_residual_two p hp _,?_⟩
  intro a
  have ex := eliminate_exact p (List.range (n+1)) (compile (hubFormula n)) a
  unfold hubFormula at ex
  rw [sum_vars_pointwise _ (pair_product_compile n (hubPairs n))] at ex
  have e := hub_residual_exact p hp n (hubPairs n) (pair_order_with_hub n) a
  rw [private_order_hub,←List.range_succ] at e
  exact ex.trans e.symm

end PvsNP.CNF.UnaryWeight
