import PvsNP.ResolutionFactorProof

/-! Compose the actual numbered proofs of every adjacent rewrite in
one freshly allocated normalization plan. No equivalence oracle is
used: each equality is represented by covered implication clauses
in the database returned by the resolution checker. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed)

def planLastOutput (start : Nat) (xs : List Nat) : List (List Nat) → Nat
  | [] => blockOutput start xs
  | ys::rest => planLastOutput (start+blockSize xs) ys rest

theorem plan_constraints_cons (p : Bool) (u : Nat) (xs : List Nat) (states : List (List Nat)) :
    constraints u (planGates p u (xs::states)) =
    constraints u (factorBlock p u xs) ++
    constraints (u+blockSize xs) (planGates p (u+blockSize xs) states) := by
  rw [planGates,ExtendedResolution.constraints_append,factor_block_length]

theorem block_move_cost_mono {a b : Nat} (le : a≤b) :
    blockMoveCost a≤blockMoveCost b := by
  have h := Nat.mul_le_mul_left binaryRuleCost le
  unfold blockMoveCost moveCost
  omega

theorem move_plan_proof {db : Formula} {p : Bool} {u L : Nat}
    {xs ys : List Nat} {states : List (List Nat)}
    (plan : MovePlan p xs states ys) (size : xs.length≤L)
    (inc : ∀ c∈constraints u (planGates p u (xs::states)),c∈db) :
    EqProof db (blockOutput u xs) (planLastOutput u xs states)
      ((blockMoveCost L+transCost)*states.length) := by
  induction states generalizing u xs with
  | nil => simpa [planLastOutput] using eq_proof_refl db (blockOutput u xs)
  | cons st rest ih =>
    have left : BlockRows db p u xs := block_rows (fun c hc =>
      inc c (by rw [plan_constraints_cons]; exact List.mem_append_left _ hc))
    have tail : ∀ c∈constraints (u+blockSize xs) (planGates p (u+blockSize xs) (st::rest)),c∈db := by
      intro c hc
      apply inc
      rw [plan_constraints_cons]
      exact List.mem_append_right _ hc
    have right : BlockRows db p (u+blockSize xs) st := block_rows (fun c hc =>
      tail c (by rw [plan_constraints_cons]; exact List.mem_append_left _ hc))
    have edge := eq_proof_weaken (block_move_proof plan.1 left right) (block_move_cost_mono size)
    have rem := ih plan.2 (Nat.le_trans (factor_move_length plan.1) size) tail
    have joined := eq_proof_trans edge rem
    change EqProof db (blockOutput u xs) (planLastOutput (u+blockSize xs) st rest)
      ((blockMoveCost L+transCost)*(st::rest).length)
    apply eq_proof_weaken joined
    rw [List.length_cons,Nat.mul_succ]
    omega

def planLastStart (start : Nat) (xs : List Nat) : List (List Nat) → Nat
  | [] => start
  | ys::rest => planLastStart (start+blockSize xs) ys rest

theorem plan_last_output {p : Bool} {u : Nat} {xs ys : List Nat} {states : List (List Nat)}
    (plan : MovePlan p xs states ys) :
    planLastOutput u xs states=blockOutput (planLastStart u xs states) ys := by
  induction states generalizing u xs with
  | nil =>
    have eq : ys=xs := plan
    subst ys
    rfl
  | cons st rest ih => exact ih plan.2

theorem plan_last_split {p : Bool} {u : Nat} {xs ys : List Nat} {states : List (List Nat)}
    (plan : MovePlan p xs states ys) :
    planLastStart u xs states+blockSize ys=u+(planGates p u (xs::states)).length := by
  induction states generalizing u xs with
  | nil =>
    have eq : ys=xs := plan
    subst ys
    simp [planLastStart,planGates,factor_block_length]
  | cons st rest ih =>
    simp only [planLastStart,planGates,List.length_append,factor_block_length]
    have h := ih (u := u+blockSize xs) plan.2
    simp only [planGates,List.length_append,factor_block_length] at h
    exact h.trans (by omega)

/-- Both a cubic fresh-gate bound and a cubic numbered-resolution
instruction bound for canonical XOR cancellation or AND idempotence
normalization. The last wire is literally the final allocated gate.
This concerns factor normalization, not arbitrary Boolean equivalence. -/
theorem allocated_normalization_proof {p : Bool} {u : Nat} {xs : List Nat}
    (fit : ∀ a∈xs,a<u) :
    ∃ states,
      MovePlan p xs states (normalizeFactors p xs) ∧
      WellFormed u (planGates p u (xs::states)) ∧
      (planGates p u (xs::states)).length≤(1+xs.length)*(xs.length^2+xs.length+1) ∧
      planLastOutput u xs states+1=u+(planGates p u (xs::states)).length ∧
      EqProof (constraints u (planGates p u (xs::states))) (blockOutput u xs)
        (planLastOutput u xs states) ((blockMoveCost xs.length+transCost)*(xs.length^2+xs.length)) := by
  obtain ⟨states,plan,count,wf,gates⟩ := allocated_normalization_plan (p := p) fit
  refine ⟨states,plan,wf,gates,?_,?_⟩
  · rw [plan_last_output plan,← plan_last_split plan]
    unfold blockOutput blockSize
    omega
  · exact eq_proof_weaken (move_plan_proof plan (Nat.le_refl _) (fun _ hc => hc))
      (Nat.mul_le_mul_left _ count)

theorem final_block_rows {db : Formula} {p : Bool} {u : Nat}
    {xs ys : List Nat} {states : List (List Nat)} (plan : MovePlan p xs states ys)
    (inc : ∀ c∈constraints u (planGates p u (xs::states)),c∈db) :
    BlockRows db p (planLastStart u xs states) ys := by
  induction states generalizing u xs with
  | nil =>
    have eq : ys=xs := plan
    subst ys
    apply block_rows
    intro c hc
    exact inc c (by rw [plan_constraints_cons]; exact List.mem_append_left _ hc)
  | cons st rest ih =>
    apply ih plan.2
    intro c hc
    exact inc c (by rw [plan_constraints_cons]; exact List.mem_append_right _ hc)

theorem block_congruence_proof {db : Formula} {p : Bool} {u v : Nat} {xs : List Nat}
    (left : BlockRows db p u xs) (right : BlockRows db p v xs) :
    EqProof db (blockOutput u xs) (blockOutput v xs)
      (2*localSteps 2 2+binaryRuleCost*xs.length) := by
  obtain ⟨ps,next,ok,len,eq⟩ := compose_equal_pins left.1 right.1
  have inc := run_subset ok
  obtain ⟨qs,out,rest,bound,final⟩ := chain_congruence
    (chain_rows_extend left.2 inc) (chain_rows_extend right.2 inc) eq named_factors_same
  refine ⟨ps++qs,out,?_,?_,?_⟩
  · rw [run_append,ok]
    exact rest
  · rw [List.length_append]
    rw [named_chain_length] at bound 
    omega
  · simpa only [named_chain_end,blockOutput] using final

theorem eq_proof_symm {db : Formula} {u v L : Nat} (h : EqProof db u v L) :
    EqProof db v u L := by
  obtain ⟨ss,out,ok,len,eq⟩ := h
  exact ⟨ss,out,ok,len,eq_symm eq⟩

def normalizeCost (n : Nat) : Nat := (blockMoveCost n+transCost)*(n^2+n)

def compareCost (n m : Nat) : Nat :=
  normalizeCost n+normalizeCost m+2*localSteps 2 2+binaryRuleCost*n+2*transCost

/-- Independently allocated plans with literally equal terminal factor
words yield a numbered equality proof of their original outputs.
The hypotheses require only actual gate coverage and combinatorial
moves. Canonical equality is not an uncharged inference rule. -/
theorem compare_plans {db : Formula} {p : Bool} {u v : Nat}
    {xs ys normal : List Nat} {left right : List (List Nat)}
    (lp : MovePlan p xs left normal) (rp : MovePlan p ys right normal)
    (lc : left.length≤xs.length^2+xs.length)
    (rc : right.length≤ys.length^2+ys.length)
    (lb : normal.length≤xs.length)
    (li : ∀ c∈constraints u (planGates p u (xs::left)),c∈db)
    (ri : ∀ c∈constraints v (planGates p v (ys::right)),c∈db) :
    EqProof db (blockOutput u xs) (blockOutput v ys) (compareCost xs.length ys.length) := by
  have l := eq_proof_weaken (move_plan_proof lp (Nat.le_refl _) li)
    (Nat.mul_le_mul_left (blockMoveCost xs.length+transCost) lc)
  have r := eq_proof_weaken (move_plan_proof rp (Nat.le_refl _) ri)
    (Nat.mul_le_mul_left (blockMoveCost ys.length+transCost) rc)
  rw [plan_last_output lp] at l
  rw [plan_last_output rp] at r
  have mid := block_congruence_proof (final_block_rows lp li) (final_block_rows rp ri)
  have proof := eq_proof_trans (eq_proof_trans l mid) (eq_proof_symm r)
  apply eq_proof_weaken proof
  have b := Nat.mul_le_mul_left binaryRuleCost lb
  unfold compareCost normalizeCost
  omega

theorem move_plan_length {p : Bool} {xs ys : List Nat} {states : List (List Nat)}
    (h : MovePlan p xs states ys) : ys.length≤xs.length := by
  induction states generalizing xs with
  | nil =>
    have e : ys=xs := h
    rw [e]
    exact Nat.le_refl _
  | cons st rest ih => exact Nat.le_trans (ih h.2) (factor_move_length h.1)

/-- Fully self-contained allocation and proof bound for two words whose
normalized factor lists coincide. Both plans extend the same original
variables by fresh ordered gates, without adding any assumptions on
the factor assignments. -/
theorem allocated_compare_proof {p : Bool} {u : Nat} {xs ys : List Nat}
    (lx : ∀ a∈xs,a<u) (ly : ∀ a∈ys,a<u)
    (eq : normalizeFactors p xs=normalizeFactors p ys) :
    ∃ left right,
      MovePlan p xs left (normalizeFactors p xs) ∧
      MovePlan p ys right (normalizeFactors p ys) ∧
      let gs := planGates p u (xs::left)
      let v := u+gs.length
      let hs := planGates p v (ys::right)
      WellFormed u (gs++hs) ∧
      (gs++hs).length≤(1+xs.length)*(xs.length^2+xs.length+1)+
        (1+ys.length)*(ys.length^2+ys.length+1) ∧
      EqProof (constraints u (gs++hs)) (blockOutput u xs) (blockOutput v ys)
        (compareCost xs.length ys.length) := by
  obtain ⟨left,lp,lc,lf⟩ := normalization_plan p xs
  obtain ⟨right,rp,rc,rf⟩ := normalization_plan p ys
  have lsize : ∀ w∈xs::left,w.length≤xs.length := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact Nat.le_refl _
    · exact (lf w h).1
  have rsize : ∀ w∈ys::right,w.length≤ys.length := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact Nat.le_refl _
    · exact (rf w h).1
  let gs := planGates p u (xs::left)
  let v := u+gs.length
  let hs := planGates p v (ys::right)
  have lw : WellFormed u gs := by
    apply plan_gates_wf
    intro w hw a ha
    rcases List.mem_cons.mp hw with rfl|h
    · exact lx a ha
    · exact lx a ((lf w h).2 a ha)
  have rwf : WellFormed v hs := by
    apply plan_gates_wf
    intro w hw a ha
    have h : a<u := by
      rcases List.mem_cons.mp hw with rfl|h
      · exact ly a ha
      · exact ly a ((rf w h).2 a ha)
    unfold v
    omega
  have lb := move_plan_length lp
  refine ⟨left,right,lp,rp,?_⟩
  dsimp only
  refine ⟨BooleanPolynomial.Calculus.Closure.wf_append lw rwf,?_,?_⟩
  · have gl := plan_gates_length (start := u) (p := p) lsize
    have hl := plan_gates_length (start := v) (p := p) rsize
    have glen : (xs::left).length≤xs.length^2+xs.length+1 := by simp; omega
    have gbound := Nat.le_trans gl (Nat.mul_le_mul_left (1+xs.length) glen)
    have hlen : (ys::right).length≤ys.length^2+ys.length+1 := by simp; omega
    have hbound := Nat.le_trans hl (Nat.mul_le_mul_left (1+ys.length) hlen)
    change (gs++hs).length≤_
    rw [List.length_append]
    change gs.length≤_ at gbound
    change hs.length≤_ at hbound
    omega
  · change EqProof (constraints u (gs++hs)) _ _ _
    apply compare_plans lp (eq.symm ▸ rp) lc rc lb
    · intro c hc
      rw [ExtendedResolution.constraints_append]
      exact List.mem_append_left _ hc
    · intro c hc
      rw [ExtendedResolution.constraints_append]
      exact List.mem_append_right _ hc

end PvsNP.CNF.ResolutionProof
