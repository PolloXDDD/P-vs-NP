import PvsNP.AffineClauseCut

/-! Exact controller combining canonical merging, complementary
coset fusion, small direct cuts, and expired-coordinate projection. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and total total_add total_congr)

def directBranch (n : Nat) (rs : System) (t : Entry) : State :=
  (rejectRows n t.1 rs).map fun s => (s,t.2)

theorem direct_valid {n : Nat} {rs : System} {t : Entry}
    (ht : t.1.Valid n) (hr : Bounded n rs) : Valid n (directBranch n rs t) := by
  intro u hu
  obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hu
  exact reject_rows_valid ht hr s hm

theorem indicators_value (ss : List Space) (c : Int) (a : Bits) :
    value (ss.map fun s => (s,c)) a=c*indicators ss a := by
  induction ss with
  | nil => simp [value,indicators]
  | cons s ss ih => simp [value,indicators,entryValue,ih,Int.mul_add]

theorem direct_value {n : Nat} {rs : System} {t : Entry} {a : Bits}
    (ht : t.1.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    value (directBranch n rs t) a=entryValue t a*indicator (!systemTest rs a) := by
  rw [directBranch,indicators_value,reject_rows_exact ht hr len,indicator_and,entryValue,Int.mul_assoc]

/-- Try disjoint emission for small systems; never keep more terms
than the signed branch. Wide clauses retain their compact two-term
signed representation rather than expanding their complement. -/
def bestBranch (n : Nat) (rs : System) (t : Entry) : State :=
  if rs.length≤2 || t.1.key.free≤2 then
    let d := directBranch n rs t
    let b := branch n rs t
    if d.length≤b.length then d else b
  else branch n rs t

theorem best_branch_valid {n : Nat} {rs : System} {t : Entry}
    (ht : t.1.Valid n) (hr : Bounded n rs) : Valid n (bestBranch n rs t) := by
  unfold bestBranch
  split
  · dsimp only
    split
    · exact direct_valid ht hr
    · exact branch_valid ht hr
  · exact branch_valid ht hr

theorem best_branch_value {n : Nat} {rs : System} {t : Entry} {a : Bits}
    (ht : t.1.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    value (bestBranch n rs t) a=entryValue t a*indicator (!systemTest rs a) := by
  unfold bestBranch
  split
  · dsimp only
    split
    · exact direct_value ht hr len
    · exact branch_value ht hr len
  · exact branch_value ht hr len

theorem best_branch_length (n : Nat) (rs : System) (t : Entry) :
    (bestBranch n rs t).length≤(branch n rs t).length := by
  unfold bestBranch
  split
  · dsimp only
    split
    · assumption
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem branch_length (n : Nat) (rs : System) (t : Entry) :
    (branch n rs t).length≤2 := by
  unfold branch
  cases intersect n t.1 rs <;> simp

theorem mass_map_const (s : List Space) (c : Int) :
    mass (s.map fun t => (t,c))=s.length*c.natAbs := by
  induction s with
  | nil => simp [mass]
  | cons t ts ih => simp [mass,ih,Nat.succ_mul,Nat.add_comm]

theorem best_branch_mass (n : Nat) (rs : System) (t : Entry) :
    mass (bestBranch n rs t)≤2*t.2.natAbs := by
  unfold bestBranch
  split
  · dsimp only
    split
    next le =>
      have b := Nat.le_trans le (branch_length n rs t)
      rw [directBranch,mass_map_const]
      exact Nat.mul_le_mul_right _ (by simpa [directBranch] using b)
    · exact branch_mass n rs t
  · exact branch_mass n rs t

def fusedExpand (n : Nat) (rs : System) (s : State) : State :=
  s.flatMap (bestBranch n rs)

theorem fused_expand_valid {n : Nat} {rs : System} {s : State}
    (hs : Valid n s) (hr : Bounded n rs) : Valid n (fusedExpand n rs s) := by
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  exact best_branch_valid (hs u hu) hr t hm

theorem fused_expand_value {n : Nat} {rs : System} {s : State} {a : Bits}
    (hs : Valid n s) (hr : Bounded n rs) (len : a.length=n) :
    value (fusedExpand n rs s) a=value s a*indicator (!systemTest rs a) := by
  induction s with
  | nil => simp [fusedExpand,value]
  | cons t ts ih =>
    change value (bestBranch n rs t++fusedExpand n rs ts) a=_
    rw [value_append,best_branch_value (hs t (by simp)) hr len,
      ih (fun u hu => hs u (by simp [hu])),value,Int.add_mul]

theorem fused_expand_mass (n : Nat) (rs : System) (s : State) :
    mass (fusedExpand n rs s)≤2*mass s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change mass (bestBranch n rs t++fusedExpand n rs ts)≤2*(t.2.natAbs+mass ts)
    rw [mass_append]
    have le := best_branch_mass n rs t
    omega

def fusedStep (n : Nat) (c : List FormLiteral) (s : State) : State :=
  compress n (fusedExpand n (falseRows c) s)

theorem fused_step_valid {n : Nat} {c : List FormLiteral} {s : State}
    (hs : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) : Valid n (fusedStep n c s) :=
  compress_valid (fused_expand_valid hs (false_rows_bounded hc))

theorem fused_step_value {n : Nat} {c : List FormLiteral} {s : State} {a : Bits}
    (hs : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) (len : a.length=n) :
    value (fusedStep n c s) a=value s a*indicator (formClauseTest c a) := by
  unfold fusedStep
  have hr := false_rows_bounded hc
  rw [compress_value (fused_expand_valid hs hr) len,fused_expand_value hs hr len,false_rows_exact]
  simp

theorem fused_step_mass (n : Nat) (c : List FormLiteral) (s : State) :
    mass (fusedStep n c s)≤2*mass s :=
  Nat.le_trans (compress_mass _ _) (fused_expand_mass _ _ _)

def fusedIterate (n : Nat) : FormCNF → State → State
  | [],s => s
  | c::f,s => fusedIterate n f (fusedStep n c s)

theorem fused_iterate_valid {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n f) : Valid n (fusedIterate n f s) := by
  induction f generalizing s with
  | nil => exact hs
  | cons c f ih =>
    exact ih (fused_step_valid hs (fun l hl => hf c (by simp) l hl))
      (fun d hd l hl => hf d (by simp [hd]) l hl)

theorem fused_iterate_value {n : Nat} {f : FormCNF} {s : State} {a : Bits}
    (hs : Valid n s) (hf : FormBounded n f) (len : a.length=n) :
    value (fusedIterate n f s) a=value s a*indicator (testForms f a) := by
  induction f generalizing s with
  | nil => simp [fusedIterate,testForms,indicator]
  | cons c f ih =>
    have hc : ∀ l∈c,l.1.1.length≤n := fun l hl => hf c (by simp) l hl
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    rw [fusedIterate,ih (fused_step_valid hs hc) ht,fused_step_value hs hc len,Int.mul_assoc,←indicator_and]
    rfl

def fusedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  scalar (fusedIterate n f (initial n rs))

theorem fused_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    fusedCount n rs f=Int.ofNat (countForms n rs f) := by
  unfold fusedCount
  rw [scalar_exact (fused_iterate_valid (initial_valid hr) hf),count_forms_exact hr hf]
  have e : total n (value (fusedIterate n f (initial n rs)))=
      total n (fun a => indicator (systemTest rs a && testForms f a)) := by
    apply total_congr
    intro a len
    rw [fused_iterate_value (initial_valid hr) hf len,initial_value hr len,indicator_and]
  rw [e,total_filter_length]
  rfl

def fusedProject (n : Nat) (s : State) : State :=
  compress n (project n s)

theorem fused_project_valid {n : Nat} {s : State} (hs : Valid (n+1) s) :
    Valid n (fusedProject n s) := compress_valid (project_valid hs)

theorem fused_project_value {n : Nat} {s : State} {a : Bits}
    (hs : Valid (n+1) s) (len : a.length=n) :
    value (fusedProject n s) a=value s (false::a)+value s (true::a) :=
  (compress_value (project_valid hs) len).trans (project_value hs len)

def fusedContract : Nat → Nat → FormCNF → State → Int
  | 0,n,f,s => scalar (fusedIterate n f s)
  | _fuel+1,_n,[],s => scalar s
  | fuel+1,0,c::f,s => fusedContract fuel 0 f (fusedStep 0 c s)
  | fuel+1,n+1,c::f,s =>
    if absentHead (c::f) then fusedContract fuel n (stripHead (c::f)) (fusedProject n s)
    else fusedContract fuel (n+1) f (fusedStep (n+1) c s)

theorem fused_integrate_step {n : Nat} {c : List FormLiteral} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n (c::f)) :
    total n (fun a => value (fusedStep n c s) a*indicator (testForms f a))=
      total n (fun a => value s a*indicator (testForms (c::f) a)) := by
  apply total_congr
  intro a len
  rw [fused_step_value hs (fun l hl => hf c (by simp) l hl) len,Int.mul_assoc,←indicator_and]
  rfl

theorem fused_integrate_project {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid (n+1) s) (h : absentHead f=true) :
    total n (fun a => value (fusedProject n s) a*indicator (testForms (stripHead f) a))=
      total (n+1) (fun a => value s a*indicator (testForms f a)) := by
  rw [total,←total_add]
  apply total_congr
  intro a len
  rw [fused_project_value hs len,strip_exact h false a,strip_exact h true a,Int.add_mul]

theorem fused_contract_exact {n : Nat} {f : FormCNF} {s : State} (fuel : Nat)
    (hs : Valid n s) (hf : FormBounded n f) :
    fusedContract fuel n f s=total n (fun a => value s a*indicator (testForms f a)) := by
  induction fuel generalizing n f s with
  | zero =>
    rw [fusedContract,scalar_exact (fused_iterate_valid hs hf)]
    exact total_congr n (fun a len => fused_iterate_value hs hf len)
  | succ fuel ih =>
    cases f with
    | nil =>
      rw [fusedContract,scalar_exact hs]
      apply total_congr
      intro a len
      simp [testForms,indicator]
    | cons c f =>
      have hc := fun l hl => hf c (by simp) l hl
      have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
      cases n with
      | zero =>
        exact (ih (fused_step_valid hs hc) ht).trans (fused_integrate_step hs hf)
      | succ n =>
        unfold fusedContract
        split
        next yes =>
          exact (ih (fused_project_valid hs) (strip_bounded hf)).trans (fused_integrate_project hs yes)
        next no =>
          exact (ih (fused_step_valid hs hc) ht).trans (fused_integrate_step hs hf)

def fusedProjectedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  fusedContract (n+f.length) n f (initial n rs)

theorem fused_projected_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    fusedProjectedCount n rs f=Int.ofNat (countForms n rs f) := by
  rw [fusedProjectedCount,fused_contract_exact _ (initial_valid hr) hf,count_forms_exact hr hf,accepted,←total_filter_length]
  apply total_congr
  intro a len
  rw [initial_value hr len,indicator_and]

end PvsNP.CNF.Affine.Frontier

namespace PvsNP.CNF.Affine

def fusedOrderedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  let g := minimizeEvents n f
  let is := expirationOrder n g
  Frontier.fusedProjectedCount n (reorderSystem n is rs) (reorderForms n is g)

theorem fused_ordered_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    fusedOrderedCount n rs f=Int.ofNat (countForms n rs f) := by
  have hg := minimize_events_bounded hf
  unfold fusedOrderedCount
  dsimp only
  rw [Frontier.fused_projected_count_exact
    (reorder_system_bounded (expiration_perm n (minimizeEvents n f)) rs)
    (reorder_forms_bounded (expiration_perm n (minimizeEvents n f)) (minimizeEvents n f)),
    reordered_count (expiration_perm n _) hr hg]
  exact dominated_count_exact hr hf |> fun h => (ordered_count_exact hr hg).symm.trans h

def fusedResidual (cap n : Nat) (p : Plan) (f : Formula) : Int :=
  fusedOrderedCount p.freeCount [] (compileForms p.forms (nonlinear cap n f))

theorem fused_residual_exact (cap n : Nat) (p : Plan) (f : Formula) :
    fusedResidual cap n p f=Int.ofNat (countResidual cap n p f) :=
  fused_ordered_exact (by simp [Bounded]) (compiled_forms_bounded p _)

def fusedSAT (cap n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (ParityProjection.value (p.run [])) then true
    else fusedResidual cap n p f>0

theorem fused_sat_equiv (cap n : Nat) (f : Formula) :
    fusedSAT cap n f=dominatedSAT cap n f := by
  unfold fusedSAT dominatedSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if test f (ParityProjection.value (p.run [])) then true else (fusedResidual cap n p f>0 : Bool))=
        (if test f (ParityProjection.value (p.run [])) then true else (dominatedResidual cap n p f>0 : Bool))
      rw [fused_residual_exact,dominated_residual_exact]

def decideFused (cap : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  fusedSAT cap (compactNames g).length (compactCNF g)

theorem decide_fused_correct (cap : Nat) (f : Formula) :
    decideFused cap f=true ↔ Satisfiable f := by
  unfold decideFused
  rw [fused_sat_equiv]
  exact decide_dominated_correct cap f

end PvsNP.CNF.Affine
