import PvsNP.ResolutionVariableSupport

/-! Allocate a canonical comparison plan for every actual product
factor. The source and target monomial rows need not share labels.
Only their actual gate coverage and canonical support correspondence
are required. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed)

def variableFactorCost (n : Nat) : Nat :=
  appendFactorCost (n+1)+compareCost (n+1) (n+1)+transCost

/-- All product factors are connected to the corresponding target
monomial outputs by genuine numbered proofs in the common enlarged
database. The only new clauses are fresh ordered normalization
definitions, with at most one cubic gate budget per original term. -/
theorem allocate_product_matches {db : Formula} {n i fresh : Nat}
    {xs ys : List MonomialPlan} {zs : List Nat}
    (le : n≤fresh) (lt : i<n)
    (left : ∀ m∈xs,m.Valid db n) (right : ∀ m∈ys,m.Valid db n)
    (fit : ∀ m∈xs,∀ a∈m.factors,a<n)
    (supports : AppendedSupports i xs ys)
    (products : ProductPairs db i (monomialOutputs xs) zs) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed fresh gs ∧
      gs.length≤wordGateBound (n+1)*xs.length ∧
      FactorPairs (fun b c => EqProof (db++constraints fresh gs) b c (variableFactorCost n))
        zs (monomialOutputs ys) := by
  induction xs generalizing db fresh ys zs with
  | nil =>
    cases ys with
    | cons y ys => exact False.elim supports
    | nil =>
      cases zs with
      | cons z zs => exact False.elim products
      | nil => exact ⟨[],trivial,by simp,trivial⟩
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim supports
    | cons b bs =>
      cases zs with
      | nil => exact False.elim products
      | cons z zs =>
        have af := left a (by simp)
        have bf := right b (by simp)
        have wordFit : ∀ u∈a.factors++[i],u<fresh := by
          intro u hu
          rcases List.mem_append.mp hu with h|h
          · have f := fit a (by simp) u h
            omega
          · have e : u=i := by simpa using h
            omega
        obtain ⟨states,plan,count,wf,len⟩ :=
          allocated_normalization_plan (p := false) wordFit
        let added : MonomialPlan := ⟨fresh,a.factors++[i],states⟩
        let headG := added.gates
        let next := fresh+headG.length
        let mid := db++constraints fresh headG
        have inc : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
        have headLen : headG.length≤wordGateBound (n+1) := by
          have l : (a.factors++[i]).length≤n+1 := by
            have al := af.1
            simp only [List.length_append,List.length_cons,List.length_nil]
            omega
          exact Nat.le_trans len (word_gate_bound_mono l)
        have addedValid : added.Valid mid (n+1) := by
          refine ⟨?_,plan,count,?_⟩
          · have al := af.1
            change (a.factors++[i]).length≤n+1
            simp only [List.length_append,List.length_cons,List.length_nil]
            omega
          · intro c hc
            exact List.mem_append_right _ hc
        have zGate : GateRows mid z (andGate a.output i) := products.1.extend inc
        have headProof := product_monomial_compare (monomial_valid_mono
          (monomial_valid_extend af inc) (by omega : n≤n+1)) addedValid rfl zGate
          (monomial_valid_mono (monomial_valid_extend bf inc) (by omega : n≤n+1)) supports.1
        have tailLeft : ∀ m∈as,m.Valid mid n :=
          fun m hm => monomial_valid_extend (left m (by simp [hm])) inc
        have tailRight : ∀ m∈bs,m.Valid mid n :=
          fun m hm => monomial_valid_extend (right m (by simp [hm])) inc
        obtain ⟨tailG,tw,tl,pairs⟩ := ih (fresh := next) (db := mid)
          (by unfold next; omega) tailLeft tailRight
          (fun m hm => fit m (by simp [hm])) supports.2 (product_pairs_extend products.2 inc)
        let out := db++constraints fresh (headG++tailG)
        have eqDB : out=mid++constraints next tailG := by
          unfold out mid next
          rw [ExtendedResolution.constraints_append,List.append_assoc]
        have headProof' : EqProof out z b.output (variableFactorCost n) := by
          rw [eqDB]
          exact eq_proof_embed headProof (fun c hc => List.mem_append_left _ hc)
        have pairs' : FactorPairs (fun b c => EqProof out b c (variableFactorCost n))
            zs (monomialOutputs bs) := by rw [eqDB]; exact pairs
        refine ⟨headG++tailG,BooleanPolynomial.Calculus.Closure.wf_append wf tw,?_,⟨headProof',pairs'⟩⟩
        rw [List.length_append,List.length_cons,Nat.mul_succ]
        omega

end PvsNP.CNF.ResolutionProof
