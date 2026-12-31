import PvsNP.AffineForms

/-! A second exact route for nonlinear residuals: a false clause
imposes a system of affine equations. Inclusion-exclusion therefore
uses Gaussian nullities rather than enumerating independent words.
This is exponential in the number of nonlinear clauses, not in the
number of affine free coordinates. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words)

def rowTest (r : Row) (w : Bits) : Bool := dot r.1 w==r.2
def systemTest (rs : System) (w : Bits) : Bool := rs.all fun r => rowTest r w

theorem system_test_exact (rs : System) (w : Bits) :
    systemTest rs w=true ↔ Model rs w := by
  simp [systemTest,Model,rowTest,Holds,List.all_eq_true]

def modelCount (n : Nat) (rs : System) : Nat :=
  match buildPlan n rs with
  | none => 0
  | some p => 2^p.freeCount

theorem model_count_exact {n : Nat} {rs : System} (h : Bounded n rs) :
    modelCount n rs=((words n).filter (systemTest rs)).length := by
  unfold modelCount
  cases e : buildPlan n rs
  · have empty : (words n).filter (systemTest rs)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hw,hm⟩ := List.mem_filter.mp ha
      exact plan_inconsistent h (ParityProjection.word_length hw) ((system_test_exact rs a).mp hm) e
    simp [empty]
  · next p =>
    have eq : ∀ a, a∈solutionWords p ↔ a∈(words n).filter (systemTest rs) := by
      intro a
      rw [solution_words_exact h e,List.mem_filter,system_test_exact]
      constructor
      · rintro ⟨len,m⟩
        exact ⟨by rw [←len]; exact InterfaceTable.mem_words a,m⟩
      · rintro ⟨mem,m⟩
        exact ⟨ParityProjection.word_length mem,m⟩
    have nd : ((words n).filter (systemTest rs)).Nodup := (ParityProjection.words_nodup n).filter (systemTest rs)
    have le := nd.length_le_of_subset (fun a ha => (eq a).mpr ha)
    have ge := (solution_words_nodup p).length_le_of_subset (fun a ha => (eq a).mp ha)
    rw [solution_words_length] at le ge
    exact Nat.le_antisymm ge le

def falseRow (l : FormLiteral) : Row :=
  (l.1.1,Bool.xor l.1.2 (!l.2))

theorem false_row_exact (l : FormLiteral) (w : Bits) :
    rowTest (falseRow l) w= !(evalForm l.1 w==l.2) := by
  change (dot l.1.1 w==Bool.xor l.1.2 (!l.2))= !(Bool.xor l.1.2 (dot l.1.1 w)==l.2)
  cases l.1.2 <;> cases l.2 <;> cases dot l.1.1 w <;> decide

def falseRows (c : List FormLiteral) : System := c.map falseRow

def formClauseTest (c : List FormLiteral) (w : Bits) : Bool :=
  c.any fun l => evalForm l.1 w==l.2

theorem false_rows_exact (c : List FormLiteral) (w : Bits) :
    systemTest (falseRows c) w= !formClauseTest c w := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change (rowTest (falseRow l) w && systemTest (falseRows c) w)=
      !( (evalForm l.1 w==l.2) || formClauseTest c w)
    rw [false_row_exact,ih]
    cases evalForm l.1 w <;> cases l.2 <;> cases formClauseTest c w <;> decide

theorem system_append (r s : System) (w : Bits) :
    systemTest (r++s) w=(systemTest r w && systemTest s w) := by simp [systemTest,List.all_append]

def FormBounded (n : Nat) (f : FormCNF) : Prop := ∀ c∈f,∀ l∈c,l.1.1.length≤n

theorem false_rows_bounded {n : Nat} {c : List FormLiteral}
    (h : ∀ l∈c,l.1.1.length≤n) : Bounded n (falseRows c) := by
  intro r hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  exact h l hl

theorem bounded_append {n : Nat} {r s : System} (hr : Bounded n r) (hs : Bounded n s) :
    Bounded n (r++s) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hr t) (hs t)

def accepted (n : Nat) (rs : System) (f : FormCNF) : List Bits :=
  (words n).filter fun w => systemTest rs w && testForms f w

theorem partition_count {α : Type} (s : List α) (p : α → Bool) :
    (s.filter p).length+(s.filter fun a => !p a).length=s.length := by
  induction s with
  | nil => rfl
  | cons a as ih => cases e : p a <;> simp [e] <;> omega

theorem accepted_positive (n : Nat) (rs : System) (c : List FormLiteral) (f : FormCNF) :
    accepted n rs (c::f)=(accepted n rs f).filter (formClauseTest c) := by
  unfold accepted
  rw [List.filter_filter]
  apply List.filter_congr
  intro w hw
  change (systemTest rs w && (formClauseTest c w && testForms f w))=
    (formClauseTest c w && (systemTest rs w && testForms f w))
  cases systemTest rs w <;> cases formClauseTest c w <;> cases testForms f w <;> decide

theorem accepted_negative (n : Nat) (rs : System) (c : List FormLiteral) (f : FormCNF) :
    accepted n (rs++falseRows c) f=(accepted n rs f).filter (fun w => !formClauseTest c w) := by
  unfold accepted
  rw [List.filter_filter]
  apply List.filter_congr
  intro w hw
  rw [system_append,false_rows_exact]
  cases systemTest rs w <;> cases formClauseTest c w <;> cases testForms f w <;> decide

def countForms (n : Nat) (rs : System) : FormCNF → Nat
  | [] => modelCount n rs
  | c::f => countForms n rs f-countForms n (rs++falseRows c) f

theorem count_forms_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    countForms n rs f=(accepted n rs f).length := by
  induction f generalizing rs with
  | nil =>
    rw [countForms,model_count_exact hr]
    simp [accepted,testForms]
  | cons c f ih =>
    have tail : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    have head := false_rows_bounded (fun l hl => hf c (by simp) l hl)
    rw [countForms,ih hr tail,ih (bounded_append hr head) tail,
      accepted_positive,accepted_negative]
    have eq := partition_count (accepted n rs f) (formClauseTest c)
    omega

theorem compiled_forms_bounded (p : Plan) (f : Formula) :
    FormBounded p.freeCount (compileForms p.forms f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  change (formAt p.forms k.index).1.length≤p.freeCount
  unfold formAt
  cases e : p.forms[k.index]?
  · exact Nat.zero_le _
  · next r =>
    exact p.forms_bound r (List.mem_of_getElem? e)

def countResidual (cap n : Nat) (p : Plan) (f : Formula) : Nat :=
  countForms p.freeCount [] (compileForms p.forms (nonlinear cap n f))

theorem count_residual_detect (cap n : Nat) (p : Plan) (f : Formula) :
    (countResidual cap n p f>0) ↔ searchForms cap n p f=true := by
  unfold countResidual searchForms
  rw [count_forms_exact (by simp [Bounded]) (compiled_forms_bounded p _)]
  simp only [accepted,systemTest,List.all_nil,Bool.true_and,List.any_eq_true]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos h
    exact ⟨w,(List.mem_filter.mp hw).1,(List.mem_filter.mp hw).2⟩
  · rintro ⟨w,hw,yes⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hw,yes⟩)

theorem count_residual_sat {cap n : Nat} {f : Formula} {p : Plan}
    (h : BooleanPolynomial.Bounded n f) (e : buildPlan n (extract cap n f)=some p) :
    (countResidual cap n p f>0) ↔ Satisfiable f :=
  (count_residual_detect cap n p f).trans (search_forms_sat h e)

/-- The recursion has exactly one leaf per subset of the nonlinear
clauses, regardless of the number of free coordinates. The theorem
counts Gaussian calls, not a total machine running time. -/
def gaussianCalls : FormCNF → Nat
  | [] => 1
  | _::f => gaussianCalls f+gaussianCalls f

theorem gaussian_calls_count (f : FormCNF) : gaussianCalls f=2^f.length := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [gaussianCalls,ih,Nat.pow_succ]; omega

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

/-- The controller tries a checked witness, then enumerates whichever
side of the residual is cheaper: free coordinates or clause events.
If neither is small, retain the original exact modular fallback. -/
def hybridSAT (cap budget n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    let g := compileForms p.forms (nonlinear cap n f)
    if testForms g (List.replicate p.freeCount false) then true else
      if g.length≤budget && g.length≤p.freeCount then countForms p.freeCount [] g>0 else
      if p.freeCount≤budget then (ParityProjection.words p.freeCount).any fun w => testForms g w
      else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f

theorem hybrid_sat_correct {cap budget n : Nat} {f : Formula} (h : BooleanPolynomial.Bounded n f) :
    hybridSAT cap budget n f=true ↔ Satisfiable f := by
  unfold hybridSAT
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
      let g := compileForms p.forms (nonlinear cap n f)
      change (if testForms g (List.replicate p.freeCount false) then true else
        if g.length≤budget && g.length≤p.freeCount then (countResidual cap n p f>0 : Bool) else
        if p.freeCount≤budget then searchForms cap n p f
        else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)=true ↔ Satisfiable f
      split
      next yes =>
        have ev : test (nonlinear cap n f) (ParityProjection.value (p.run []))=true := by
          change testForms (compileForms p.forms (nonlinear cap n f)) (List.replicate p.freeCount false)=true at yes
          rw [test_forms_exact,p.forms_eval _ (by simp),p.run_zero] at yes
          exact yes
        exact ⟨fun _ => ⟨_,(nonlinear_exact (plan_model e [])).mp ((test_exact _ _).mp ev)⟩,fun _ => rfl⟩
      next no =>
        split
        · rw [decide_eq_true_eq]
          exact count_residual_sat h e
        · split
          · exact search_forms_sat h e
          · exact UnaryWeight.Compression.sat_correct _ h

def decideHybrid (cap budget : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  hybridSAT cap budget (compactNames g).length (compactCNF g)

theorem decide_hybrid_correct (cap budget : Nat) (f : Formula) :
    decideHybrid cap budget f=true ↔ Satisfiable f :=
  (hybrid_sat_correct (compact_bounded _)).trans
    ((compact_sat _).trans (DecisionSimplify.preprocess_sat f))

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine
open ParityProjection (words value)

def residualWords (cap n : Nat) (p : Plan) (f : Formula) : List Bits :=
  (words p.freeCount).filter fun w => testForms (compileForms p.forms (nonlinear cap n f)) w

theorem residual_word_exact (cap n : Nat) (p : Plan) (f : Formula) :
    countResidual cap n p f=(residualWords cap n p f).length := by
  unfold countResidual residualWords
  rw [count_forms_exact (by simp [Bounded]) (compiled_forms_bounded p _)]
  simp [accepted,systemTest]

/-- The count is not merely equisatisfiability: before pure-literal
preprocessing, it equals the original CNF model count at width n.
The plan is a bijection between accepted seed words and models. -/
theorem count_residual_exact {cap n : Nat} {f : Formula} {p : Plan}
    (e : buildPlan n (extract cap n f)=some p) :
    countResidual cap n p f=((words n).filter fun a => test f (value a)).length := by
  rw [residual_word_exact]
  let seeds := residualWords cap n p f
  let models := seeds.map p.run
  let direct := (words n).filter fun a => test f (value a)
  have nd : models.Nodup := by
    change (seeds.map p.run).Nodup
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hn : seeds.Nodup := (ParityProjection.words_nodup p.freeCount).filter _
    apply hn.imp_of_mem
    intro u v hu hv ne eq
    exact ne (p.run_injective (ParityProjection.word_length (List.mem_filter.mp hu).1)
      (ParityProjection.word_length (List.mem_filter.mp hv).1) eq)
  have dd : direct.Nodup := (ParityProjection.words_nodup n).filter _
  have eq : ∀ a, a∈models ↔ a∈direct := by
    intro a
    constructor
    · intro ha
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      obtain ⟨mem,yes⟩ := List.mem_filter.mp hw
      have wl := ParityProjection.word_length mem
      have al := (p.run_length w).trans (plan_sound (extract_bounded cap n f) e).1
      refine List.mem_filter.mpr ⟨by rw [←al]; exact InterfaceTable.mem_words _,?_⟩
      rw [test_forms_exact,p.forms_eval w wl] at yes
      exact (test_exact _ _).mpr ((nonlinear_exact (plan_model e w)).mp ((test_exact _ _).mp yes))
    · intro ha
      obtain ⟨mem,yes⟩ := List.mem_filter.mp ha
      have al := ParityProjection.word_length mem
      have m := (test_exact _ _).mp yes
      have affine := extract_sound (cap:=cap) (n:=n) m
      rw [read_roundtrip n a al] at affine
      obtain ⟨w,wl,run⟩ := plan_covers (extract_bounded cap n f) al affine e
      apply List.mem_map.mpr
      refine ⟨w,List.mem_filter.mpr ⟨by rw [←wl]; exact InterfaceTable.mem_words _,?_⟩,run⟩
      rw [test_forms_exact,p.forms_eval w wl,run]
      exact (test_exact _ _).mpr (fun c hc => m c (List.mem_filter.mp hc).1)
  have le := nd.length_le_of_subset (fun a ha => (eq a).mp ha)
  have ge := dd.length_le_of_subset (fun a ha => (eq a).mpr ha)
  have len : models.length=direct.length := Nat.le_antisymm le ge
  simpa [models,seeds,direct] using len

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine
open ParityProjection (words value)
open DecisionDiagram.Branching.CoverTable.Signed (total indicator)

theorem total_filter_length (n : Nat) (b : Bits → Bool) :
    total n (fun w => indicator (b w))=Int.ofNat ((words n).filter b).length := by
  induction n generalizing b with
  | zero => cases e : b [] <;> simp [total,words,indicator,e]
  | succ n ih =>
    simp only [total,words,List.filter_append,List.length_append,List.filter_map,List.length_map]
    rw [ih (fun w => b (false::w)),ih (fun w => b (true::w))]
    rfl

theorem count_residual_cube_count {cap n : Nat} {f : Formula} {p : Plan}
    (e : buildPlan n (extract cap n f)=some p) :
    Int.ofNat (countResidual cap n p f)=BooleanPolynomial.cubeCount n f := by
  rw [count_residual_exact e,BooleanPolynomial.cubeCount,total_filter_length]
  rfl

end PvsNP.CNF.Affine
