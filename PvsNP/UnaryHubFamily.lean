import PvsNP.UnaryBounds

/-! A connected family where eliminating the private variables creates
a product of nonconstant unary sums on a shared hub branch.
The model count is proved independently of the weighted solver. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open ResidueTable (sumVars sum_vars_pointwise sum_vars_perm)
open VariableElimination (override)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open BooleanPolynomial (Bounded cubeCount)

abbrev Pair := Nat × Nat

def pairOrder (ps : List Pair) : List Nat := ps.flatMap fun q => [q.1,q.2]

def hubClauses (h : Nat) (ps : List Pair) : Formula :=
  ps.map fun q => [⟨q.1,true⟩,⟨h,true⟩,⟨q.2,true⟩]

def pairProduct (h : Nat) : List Pair → Assignment → Int
  | [],_ => 1
  | q::ps,a => indicator (a q.1 || a h || a q.2)*pairProduct h ps a

theorem pair_product_compile (h : Nat) (ps : List Pair) (a : Assignment) :
    factorProduct (compile (hubClauses h ps)) a=pairProduct h ps a := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change indicator (InterfaceTable.clauseTest [⟨q.1,true⟩,⟨h,true⟩,⟨q.2,true⟩] a)*
      factorProduct (compile (hubClauses h ps)) a=_
    rw [ih,pairProduct]
    simp [InterfaceTable.clauseTest,Bool.or_assoc]

theorem pair_product_absent {h x : Nat} {ps : List Pair} (nh : x≠h)
    (no : x∉pairOrder ps) (a : Assignment) (b : Bool) :
    pairProduct h ps (override a x b)=pairProduct h ps a := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    have e : x≠q.1 ∧ x≠q.2 ∧ x∉pairOrder ps := by
      simpa [pairOrder] using no
    have n1 : q.1≠x := Ne.symm e.1
    have n2 : q.2≠x := Ne.symm e.2.1
    simp only [pairProduct,override,n1,n2,Ne.symm nh,ite_false]
    rw [ih e.2.2]

theorem sum_vars_append (xs ys : List Nat) (f : Assignment → Int) (a : Assignment) :
    sumVars (xs++ys) f a=sumVars ys (fun b => sumVars xs f b) a := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem sum_mul_outside (xs : List Nat) (f g : Assignment → Int)
    (indep : ∀ x∈xs,∀ a : Assignment,∀ b : Bool,g (override a x b)=g a)
    (a : Assignment) :
    sumVars xs (fun w => f w*g w) a=sumVars xs f a*g a := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumVars]
    have h : ∀ w : Assignment,
        f (override w x false)*g (override w x false)+f (override w x true)*g (override w x true)=
        (f (override w x false)+f (override w x true))*g w := by
      intro w
      rw [indep x (by simp),indep x (by simp),Int.add_mul]
    rw [sum_vars_pointwise xs h]
    exact ih _ (fun y hy => indep y (by simp [hy]))

def hubBase (h : Nat) (a : Assignment) : Int := if a h then 4 else 3

theorem pair_sum_two (h : Nat) (q : Pair) (ps : List Pair)
    (nh1 : q.1≠h) (nh2 : q.2≠h) (apart : q.1≠q.2)
    (no1 : q.1∉pairOrder ps) (no2 : q.2∉pairOrder ps) (a : Assignment) :
    sumVars [q.1,q.2] (pairProduct h (q::ps)) a=pairProduct h ps a*hubBase h a := by
  simp only [sumVars,pairProduct]
  have e1 := pair_product_absent nh1 no1 (override a q.2 false) false
  have e2 := pair_product_absent nh1 no1 (override a q.2 false) true
  have e3 := pair_product_absent nh1 no1 (override a q.2 true) false
  have e4 := pair_product_absent nh1 no1 (override a q.2 true) true
  rw [e1,e2,e3,e4,pair_product_absent nh2 no2 a false,pair_product_absent nh2 no2 a true]
  cases b : a h <;>
    simp [override,Ne.symm nh1,Ne.symm nh2,Ne.symm apart,b,indicator,hubBase] <;> omega

theorem pair_sum (h : Nat) (ps : List Pair) (nd : (h::pairOrder ps).Nodup) (a : Assignment) :
    sumVars (pairOrder ps) (pairProduct h ps) a=(hubBase h a)^ps.length := by
  induction ps with
  | nil => simp [pairOrder,pairProduct,sumVars]
  | cons q ps ih =>
    change (h::q.1::q.2::pairOrder ps).Nodup at nd
    have hno := (List.nodup_cons.mp nd).1
    have qno := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    have yno := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1
    have tail := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2
    have nh1 : q.1≠h := fun e => hno (e ▸ List.mem_cons_self ..)
    have nh2 : q.2≠h := fun e => hno (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have apart : q.1≠q.2 := fun e => qno (e ▸ List.mem_cons_self ..)
    have no1 : q.1∉pairOrder ps := fun e => qno (List.mem_cons_of_mem _ e)
    have htail : h∉pairOrder ps := fun e => hno (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
    have nd' : (h::pairOrder ps).Nodup := List.nodup_cons.mpr ⟨htail,tail⟩
    change sumVars ([q.1,q.2]++pairOrder ps) (pairProduct h (q::ps)) a=_
    rw [sum_vars_append,sum_vars_pointwise _ (pair_sum_two h q ps nh1 nh2 apart no1 yno)]
    rw [sum_mul_outside]
    · rw [ih nd',List.length_cons,Int.pow_succ]
    · intro x hx w b
      have ne : h≠x := fun e => htail (e.symm ▸ hx)
      simp [hubBase,override,ne]

def hubPairs (n : Nat) : List Pair := (List.range n).map fun i => (i,n+1+i)
def hubFormula (n : Nat) : Formula := hubClauses n (hubPairs n)

theorem pair_order_mem {n x : Nat} :
    x∈pairOrder (hubPairs n) ↔ x<n ∨ (n<x ∧ x<2*n+1) := by
  unfold pairOrder hubPairs
  simp only [List.flatMap_map,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,eq | eq⟩ <;> omega
  · rintro (h | ⟨h,k⟩)
    · exact ⟨x,h,Or.inl rfl⟩
    · exact ⟨x-(n+1),by omega,Or.inr (by omega)⟩

theorem pair_order_nodup (n : Nat) : (pairOrder (hubPairs n)).Nodup := by
  unfold pairOrder hubPairs
  rw [List.flatMap_map,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i hi
    apply List.pairwise_cons.mpr
    simp
  · apply List.nodup_range.imp_of_mem
    intro i j hi hj ne a ha b hb eq
    have il := List.mem_range.mp hi
    have jl := List.mem_range.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

theorem pair_order_with_hub (n : Nat) : (n::pairOrder (hubPairs n)).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨fun h => by have e := pair_order_mem.mp h; omega,pair_order_nodup n⟩

theorem pair_order_perm (n : Nat) :
    (List.range (2*n+1)).Perm (pairOrder (hubPairs n)++[n]) := by
  have nd : (pairOrder (hubPairs n)++[n]).Nodup := by
    rw [List.nodup_append]
    refine ⟨pair_order_nodup n,by simp,?_⟩
    intro a ha b hb eq
    simp at hb
    subst b
    subst a
    have h := pair_order_mem.mp ha
    omega
  apply (List.perm_ext_iff_of_nodup List.nodup_range nd).mpr
  intro x
  rw [List.mem_range,List.mem_append,pair_order_mem]
  simp
  omega

theorem hub_bounded (n : Nat) : Bounded (2*n+1) (hubFormula n) := by
  intro c hc l hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have lt := List.mem_range.mp hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp <;> omega

/-- The exact count of the connected n-arm ternary hub family is
3^n+4^n, independent of the modular contraction evaluator. -/
theorem hub_count (n : Nat) : cubeCount (2*n+1) (hubFormula n)=(3:Int)^n+(4:Int)^n := by
  rw [←ResidueTable.sum_compile_count (hub_bounded n) (fun _ => false)]
  rw [←sum_vars_pointwise _ (compile_product (hubFormula n))]
  unfold hubFormula
  rw [sum_vars_pointwise _ (pair_product_compile n (hubPairs n)),
    sum_vars_perm (pair_order_perm n),sum_vars_append,
    sum_vars_pointwise _ (pair_sum n (hubPairs n) (pair_order_with_hub n))]
  simp [sumVars,hubPairs,hubBase,override]

theorem hub_modular_count (p : Int) (n : Nat) :
    count p (2*n+1) (hubFormula n)=((3:Int)^n+(4:Int)^n)%p := by
  rw [count_exact (hub_bounded n),hub_count]

end PvsNP.CNF.UnaryWeight
