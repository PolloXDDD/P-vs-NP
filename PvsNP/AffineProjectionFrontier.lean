import PvsNP.AffineFrontierBounds

/-! Exact affine projection of a coordinate that has expired from
all future clauses. Every fiber has size one (pivot) or two (free),
so the projected signed coefficient absorbs this size. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and total total_add total_mul total_congr)

def fiber (rs : System) : Int :=
  match select rs with
  | none => 2
  | some _ => 1

theorem reduce_indicator (rs : System) (a : Bits) :
    fiber rs*indicator (systemTest (reduce rs (select rs)) a)=
      indicator (systemTest rs (false::a))+indicator (systemTest rs (true::a)) := by
  cases ep : select rs with
  | none =>
    have lo : systemTest rs (false::a)=systemTest (reduce rs none) a := by
      apply Bool.eq_iff_iff.mpr
      rw [system_test_exact,system_test_exact]
      exact (reduce_none_exact (no_pivot ep)).symm
    have hi : systemTest rs (true::a)=systemTest (reduce rs none) a := by
      apply Bool.eq_iff_iff.mpr
      rw [system_test_exact,system_test_exact]
      exact (reduce_none_exact (no_pivot ep)).symm
    simp only [fiber,ep,lo,hi]
    cases systemTest (reduce rs none) a <;> decide
  | some r =>
    have hp := selected ep
    have ex := reduce_exists rs a
    rw [ep] at ex
    cases m : systemTest (reduce rs (some r)) a
    · have bad (b : Bool) : systemTest rs (b::a)=false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have good := ex.mpr ⟨b,(system_test_exact _ _).mp yes⟩
        have eq := (system_test_exact _ _).mpr good
        rw [m] at eq
        contradiction
      simp [fiber,ep,bad,indicator]
    · have model := (system_test_exact _ _).mp m
      obtain ⟨b,hb⟩ := ex.mp model
      have yes := (system_test_exact _ _).mpr hb
      have no : systemTest rs ((!b)::a)=false := by
        apply Bool.eq_false_iff.mpr
        intro good
        have t := pivot_unique hp.2 (hb r hp.1)
        have t' := pivot_unique hp.2 (((system_test_exact _ _).mp good) r hp.1)
        have eq : b= !b := t.trans t'.symm
        cases b <;> contradiction
      cases b <;> simp_all [fiber,indicator]

def projectEntry (n : Nat) (t : Entry) : State :=
  let rs := t.1.basis
  match normalizeSpace n (reduce rs (select rs)) with
  | none => []
  | some s => [(s,t.2*fiber rs)]

theorem project_entry_valid {n : Nat} {t : Entry}
    (h : t.1.Valid (n+1)) : Valid n (projectEntry n t) := by
  unfold projectEntry
  dsimp only
  cases e : normalizeSpace n (reduce t.1.basis (select t.1.basis))
  · intro s hs; contradiction
  · next s =>
    intro u hu
    have eq : u=(s,t.2*fiber t.1.basis) := by simpa using hu
    subst u
    exact (normalize_space_valid (select_bounded h.1) e).1

theorem project_entry_value {n : Nat} {t : Entry} {a : Bits}
    (h : t.1.Valid (n+1)) (len : a.length=n) :
    value (projectEntry n t) a=entryValue t (false::a)+entryValue t (true::a) := by
  have eq := reduce_indicator t.1.basis a
  unfold projectEntry
  dsimp only
  cases e : normalizeSpace n (reduce t.1.basis (select t.1.basis)) with
  | none =>
    have no : systemTest (reduce t.1.basis (select t.1.basis)) a=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact normalize_space_none (select_bounded h.1) e a len ((system_test_exact _ _).mp yes)
    rw [no,show indicator false=0 from rfl,Int.mul_zero] at eq
    simp only [value,entryValue,←Int.mul_add,←eq,Int.mul_zero]
  | some s =>
    have same : systemTest s.basis a=systemTest (reduce t.1.basis (select t.1.basis)) a := by
      apply Bool.eq_iff_iff.mpr
      simp only [system_test_exact]
      exact (normalize_space_valid (select_bounded h.1) e).2.1 a len
    simp only [value,entryValue,Int.add_zero,same,Int.mul_assoc,eq,Int.mul_add]

def project (n : Nat) (s : State) : State :=
  compact (s.flatMap (projectEntry n))

theorem project_raw_valid {n : Nat} {s : State} (h : Valid (n+1) s) :
    Valid n (s.flatMap (projectEntry n)) := by
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  exact project_entry_valid (h u hu) t hm

theorem project_valid {n : Nat} {s : State} (h : Valid (n+1) s) : Valid n (project n s) :=
  compact_valid (project_raw_valid h)

theorem project_raw_value {n : Nat} {s : State} {a : Bits}
    (h : Valid (n+1) s) (len : a.length=n) :
    value (s.flatMap (projectEntry n)) a=value s (false::a)+value s (true::a) := by
  induction s with
  | nil => simp [value]
  | cons t ts ih =>
    rw [List.flatMap_cons,value_append,project_entry_value (h t (by simp)) len,
      ih (fun u hu => h u (by simp [hu]))]
    simp only [value]
    omega

theorem project_value {n : Nat} {s : State} {a : Bits}
    (h : Valid (n+1) s) (len : a.length=n) :
    value (project n s) a=value s (false::a)+value s (true::a) := by
  rw [project,compact_value (project_raw_valid h) len,project_raw_value h len]

def absentHead (f : FormCNF) : Bool :=
  f.all fun c => c.all fun l => !head l.1

def stripHead (f : FormCNF) : FormCNF :=
  f.map fun c => c.map fun l => (tail l.1,l.2)

theorem form_strip (l : FormLiteral) (b : Bool) (a : Bits)
    (h : head l.1=false) : evalForm l.1 (b::a)=evalForm (tail l.1) a := by
  unfold evalForm tail
  rw [dot_cons]
  change l.1.1.headD false=false at h
  rw [h]
  simp

theorem strip_exact {f : FormCNF} (h : absentHead f=true) (b : Bool) (a : Bits) :
    testForms f (b::a)=testForms (stripHead f) a := by
  apply Bool.eq_iff_iff.mpr
  simp only [testForms,List.all_eq_true]
  have hf : ∀ c∈f,∀ l∈c,head l.1=false := by
    intro c hc l hl
    have eq := List.all_eq_true.mp (List.all_eq_true.mp h c hc) l hl
    simpa using eq
  constructor
  · intro yes c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (yes d hd)
    exact List.any_eq_true.mpr ⟨(tail l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,
      by simpa [form_strip l b a (hf d hd l hl)] using eq⟩
  · intro yes c hc
    have mem : c.map (fun l => (tail l.1,l.2))∈stripHead f := List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp (yes _ mem)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    exact List.any_eq_true.mpr ⟨l,hl,by simpa [form_strip l b a (hf c hc l hl)] using eq⟩

theorem strip_bounded {n : Nat} {f : FormCNF} (h : FormBounded (n+1) f) :
    FormBounded n (stripHead f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  have le := h d hd r hr
  simp [tail]
  omega

/-- Only the leading coordinate is projected. It must be absent
from ALL remaining clauses. The fallback after finite fuel is the
ordinary exact frontier, so correctness does not depend on fuel. -/
def contract : Nat → Nat → FormCNF → State → Int
  | 0,n,f,s => scalar (iterate n f s)
  | _fuel+1,_n,[],s => scalar s
  | fuel+1,0,c::f,s => contract fuel 0 f (step 0 c s)
  | fuel+1,n+1,c::f,s =>
    if absentHead (c::f) then contract fuel n (stripHead (c::f)) (project n s)
    else contract fuel (n+1) f (step (n+1) c s)

theorem integrate_iterate {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n f) :
    scalar (iterate n f s)=total n (fun a => value s a*indicator (testForms f a)) := by
  rw [scalar_exact (iterate_valid hs hf)]
  exact total_congr n (fun a len => iterate_value hs hf len)

theorem integrate_step {n : Nat} {c : List FormLiteral} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n (c::f)) :
    total n (fun a => value (step n c s) a*indicator (testForms f a))=
      total n (fun a => value s a*indicator (testForms (c::f) a)) := by
  apply total_congr
  intro a len
  rw [step_value hs (fun l hl => hf c (by simp) l hl) len,Int.mul_assoc,←indicator_and]
  rfl

theorem integrate_project {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid (n+1) s) (h : absentHead f=true) :
    total n (fun a => value (project n s) a*indicator (testForms (stripHead f) a))=
      total (n+1) (fun a => value s a*indicator (testForms f a)) := by
  rw [total,←total_add]
  apply total_congr
  intro a len
  rw [project_value hs len,strip_exact h false a,strip_exact h true a,Int.add_mul]

theorem contract_exact {n : Nat} {f : FormCNF} {s : State} (fuel : Nat)
    (hs : Valid n s) (hf : FormBounded n f) :
    contract fuel n f s=total n (fun a => value s a*indicator (testForms f a)) := by
  induction fuel generalizing n f s with
  | zero => exact integrate_iterate hs hf
  | succ fuel ih =>
    cases f with
    | nil =>
      rw [contract,scalar_exact hs]
      apply total_congr
      intro a len
      simp [testForms,indicator]
    | cons c f =>
      have hc := fun l hl => hf c (by simp) l hl
      have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
      cases n with
      | zero =>
        exact (ih (step_valid hs hc) ht).trans (integrate_step hs hf)
      | succ n =>
        unfold contract
        split
        next yes =>
          exact (ih (project_valid hs) (strip_bounded hf)).trans (integrate_project hs yes)
        next no =>
          exact (ih (step_valid hs hc) ht).trans (integrate_step hs hf)

def projectedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  contract (n+f.length) n f (initial n rs)

theorem projected_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    projectedCount n rs f=Int.ofNat (countForms n rs f) := by
  rw [projectedCount,contract_exact _ (initial_valid hr) hf,count_forms_exact hr hf,accepted,←total_filter_length]
  apply total_congr
  intro a len
  rw [initial_value hr len,indicator_and]

end PvsNP.CNF.Affine.Frontier

namespace PvsNP.CNF.Affine.Frontier

theorem project_entry_mass (n : Nat) (t : Entry) :
    mass (projectEntry n t)≤2*t.2.natAbs := by
  unfold projectEntry
  dsimp only
  cases e : normalizeSpace n (reduce t.1.basis (select t.1.basis))
  · exact Nat.zero_le _
  · simp only [mass,Int.natAbs_mul,Nat.add_zero,fiber]
    cases select t.1.basis <;> simp <;> omega

theorem project_raw_mass (n : Nat) (s : State) :
    mass (s.flatMap (projectEntry n))≤2*mass s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.flatMap_cons,mass_append,mass]
    have le := project_entry_mass n t
    omega

theorem project_mass (n : Nat) (s : State) : mass (project n s)≤2*mass s :=
  Nat.le_trans (compact_mass _) (project_raw_mass n s)

open DecisionDiagram.Branching.CoverTable.Signed (total total_add total_congr)

/-- The full remaining scalar after projection has exactly the same
value even when the distinct affine spaces collapse to one key. -/
theorem scalar_project {n : Nat} {s : State} (h : Valid (n+1) s) :
    scalar (project n s)=scalar s := by
  rw [scalar_exact (project_valid h),scalar_exact h,total,←total_add]
  exact total_congr n (fun a len => project_value h len)

end PvsNP.CNF.Affine.Frontier
