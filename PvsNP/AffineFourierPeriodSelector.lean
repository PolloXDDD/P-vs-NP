import PvsNP.AffineFourierPeriodOracle

/-! A single SAT instance witnesses implication failure. One selector
bit per target clause is enough: at least one is true, and every
selected clause must be false. This avoids even the list of separate
SAT queries. All selectors are ordinary Boolean variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def prefixLiteral (m : Nat) (l : FormLiteral) : FormLiteral :=
  ((List.replicate m false++l.1.1,l.1.2),l.2)

def prefixFormula (m : Nat) (f : FormCNF) : FormCNF :=
  f.map (List.map (prefixLiteral m))

theorem prefix_dot {s a u : Bits} {m : Nat} (hs : s.length=m) :
    dot (List.replicate m false++u) (s++a)=dot u a := by
  induction s generalizing m with
  | nil =>
    have e : m=0 := hs.symm
    subst m
    rfl
  | cons b bs ih =>
    cases m with
    | zero => simp at hs
    | succ m =>
      simpa [List.replicate_succ,dot] using (ih (m:=m) (by simpa using hs))

theorem prefix_formula_exact {m : Nat} {s a : Bits} (hs : s.length=m) (f : FormCNF) :
    testForms (prefixFormula m f) (s++a)=testForms f a := by
  simp [prefixFormula,prefixLiteral,testForms,List.all_map,List.any_map,Function.comp_def,evalForm,prefix_dot hs]

theorem prefix_formula_bounded {m n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    FormBounded (m+n) (prefixFormula m f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  change (List.replicate m false++u.1.1).length≤m+n
  simp only [List.length_append,List.length_replicate]
  exact Nat.add_le_add_left (hf d hd u hu) _

theorem prefix_formula_length (m : Nat) (f : FormCNF) :
    (prefixFormula m f).length=f.length := by simp [prefixFormula]

theorem prefix_formula_degree (m : Nat) (f : FormCNF) :
    degree (prefixFormula m f)=degree f := by simp [degree,prefixFormula,List.map_map,Function.comp_def]

def headSelector (sign : Bool) : FormLiteral := (([true],false),sign)

def choiceClause : Nat → List FormLiteral
  | 0 => []
  | m+1 => headSelector true::(choiceClause m).map shiftGateLiteral

theorem choice_clause_length (m : Nat) : (choiceClause m).length=m := by
  induction m <;> simp_all [choiceClause]

theorem choice_clause_exact {m : Nat} {s a : Bits} (hs : s.length=m) :
    formClauseTest (choiceClause m) (s++a)=s.any id := by
  induction m generalizing s with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp hs
    subst s
    rfl
  | succ m ih =>
    cases s with
    | nil => simp at hs
    | cons b s =>
      have len : s.length=m := by simpa using hs
      have eq : formClauseTest (choiceClause (m+1)) ((b::s)++a)=
          (b || formClauseTest (choiceClause m) (s++a)) := by
        simp [choiceClause,formClauseTest,List.any_map,Function.comp_def,headSelector,shiftGateLiteral,evalForm,dot]
      rw [eq,ih len]
      rfl

theorem choice_clause_mask_bound {m : Nat} {l : FormLiteral} (hl : l∈choiceClause m) :
    l.1.1.length≤m := by
  induction m generalizing l with
  | zero => contradiction
  | succ m ih =>
    rcases List.mem_cons.mp hl with rfl | h
    · simp [headSelector]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih hu)

def conditionalReject (m : Nat) (c : List FormLiteral) : FormCNF :=
  c.map fun l => [headSelector false,prefixLiteral (m+1) (l.1,!l.2)]

def selectorChecks : FormCNF → FormCNF
  | [] => []
  | c::g => conditionalReject g.length c++prefixFormula 1 (selectorChecks g)

def selectedFalse : Bits → FormCNF → Bits → Bool
  | b::s,c::g,a => (!b || !formClauseTest c a) && selectedFalse s g a
  | _,_,_ => true

theorem conditional_reject_exact {m : Nat} {s a : Bits} (hs : s.length=m)
    (b : Bool) (c : List FormLiteral) :
    testForms (conditionalReject m c) ((b::s)++a)=(!b || !formClauseTest c a) := by
  induction c with
  | nil => simp [conditionalReject,testForms,formClauseTest]
  | cons l ls ih =>
    have len : (b::s).length=m+1 := by simp [hs]
    have lit : evalForm (prefixLiteral (m+1) (l.1,!l.2)).1 ((b::s)++a)=evalForm l.1 a := by
      simp only [prefixLiteral,evalForm,prefix_dot len]
    have e : evalForm (headSelector false).1 ((b::s)++a)=b := by simp [headSelector,evalForm,dot]
    change ((evalForm (headSelector false).1 ((b::s)++a)==false ||
      (evalForm (prefixLiteral (m+1) (l.1,!l.2)).1 ((b::s)++a)== !l.2 || false)) &&
      testForms (conditionalReject m ls) ((b::s)++a))=_
    rw [e,lit,ih]
    change ((b==false || (evalForm l.1 a== !l.2 || false)) && (!b || !formClauseTest ls a))=
      (!b || !(evalForm l.1 a==l.2 || formClauseTest ls a))
    cases b <;> cases l.2 <;> cases evalForm l.1 a <;> cases formClauseTest ls a <;> decide

theorem selector_checks_exact {s a : Bits} {g : FormCNF} (hs : s.length=g.length) :
    testForms (selectorChecks g) (s++a)=selectedFalse s g a := by
  induction g generalizing s with
  | nil =>
    have e : s=[] := List.length_eq_zero_iff.mp hs
    subst s
    rfl
  | cons c g ih =>
    cases s with
    | nil => simp at hs
    | cons b s =>
      have len : s.length=g.length := by simpa using hs
      rw [selectorChecks,test_forms_append,conditional_reject_exact len]
      have e : (b::s)++a=[b]++(s++a) := rfl
      rw [e,prefix_formula_exact (m:=1) (rfl : ([b] : Bits).length=1),ih len]
      rfl

theorem selected_false_witness {g : FormCNF} {a : Bits} :
    (∃ s : Bits,s.length=g.length ∧ s.any id=true ∧ selectedFalse s g a=true) ↔ testForms g a=false := by
  induction g with
  | nil =>
    constructor
    · rintro ⟨s,hs,h,_⟩
      have e : s=[] := List.length_eq_zero_iff.mp hs
      simp [e] at h
    · intro h; contradiction
  | cons c g ih =>
    constructor
    · rintro ⟨s,hs,yes,valid⟩
      cases s with
      | nil => simp at hs
      | cons b s =>
        have len : s.length=g.length := by simpa using hs
        change (b || s.any id)=true at yes
        change ((!b || !formClauseTest c a) && selectedFalse s g a)=true at valid
        rw [Bool.and_eq_true] at valid
        change (formClauseTest c a && testForms g a)=false
        cases b with
        | false =>
          have tail := ih.mp ⟨s,len,by simpa using yes,valid.2⟩
          simp [tail]
        | true =>
          have head := valid.1
          simp at head
          simp [head]
    · intro h
      change (formClauseTest c a && testForms g a)=false at h
      cases e : formClauseTest c a with
      | false =>
        have z : ∀ g : FormCNF,selectedFalse (List.replicate g.length false) g a=true := by
          intro g
          induction g <;> simp_all [List.replicate_succ,selectedFalse]
        exact ⟨true::List.replicate g.length false,by simp,by simp,by simp [selectedFalse,e,z]⟩
      | true =>
        have tail : testForms g a=false := by simpa [e] using h
        obtain ⟨s,len,yes,valid⟩ := ih.mpr tail
        exact ⟨false::s,by simp [len],by simpa using yes,by simp [selectedFalse,valid]⟩

def implicationInstance (f g : FormCNF) : FormCNF :=
  prefixFormula g.length f++[choiceClause g.length]++selectorChecks g

theorem implication_instance_exact {s a : Bits} {g : FormCNF} (hs : s.length=g.length) (f : FormCNF) :
    testForms (implicationInstance f g) (s++a)=
      (testForms f a && s.any id && selectedFalse s g a) := by
  rw [implicationInstance,test_forms_append,test_forms_append,prefix_formula_exact hs,selector_checks_exact hs]
  change (testForms f a && (formClauseTest (choiceClause g.length) (s++a) && true) && selectedFalse s g a)=_
  rw [choice_clause_exact hs,Bool.and_true]

theorem implication_instance_sat {n : Nat} (f g : FormCNF) :
    (∃ w : Bits,w.length=g.length+n ∧ testForms (implicationInstance f g) w=true) ↔
      ∃ a : Bits,a.length=n ∧ testForms f a=true ∧ testForms g a=false := by
  constructor
  · rintro ⟨w,hw,yes⟩
    let s := w.take g.length
    let a := w.drop g.length
    have len : s.length=g.length := by simp [s,hw]
    have la : a.length=n := by simp [a,hw]
    have e : s++a=w := List.take_append_drop _ _
    rw [←e,implication_instance_exact len] at yes
    rw [Bool.and_eq_true,Bool.and_eq_true] at yes
    exact ⟨a,la,yes.1.1,selected_false_witness.mp ⟨s,len,yes.1.2,yes.2⟩⟩
  · rintro ⟨a,ha,hf,hg⟩
    obtain ⟨s,hs,yes,valid⟩ := selected_false_witness.mpr hg
    exact ⟨s++a,by simp [hs,ha],by rw [implication_instance_exact hs f]; simp [hf,yes,valid]⟩

def periodInstance (k : Bits) (f : FormCNF) : FormCNF :=
  implicationInstance f (translateFormula k f)

theorem period_instance_sat {n : Nat} {k : Bits} {f : FormCNF} (hk : k.length=n) :
    (∃ w : Bits,w.length=f.length+n ∧ testForms (periodInstance k f) w=true) ↔
      ¬ SemanticPeriod n f k := by
  rw [period_iff_one_implication hk]
  rw [periodInstance,←translate_formula_length k f]
  rw [implication_instance_sat]
  constructor
  · rintro ⟨a,ha,hf,hg⟩ h
    rw [translate_formula_exact,h a ha hf] at hg
    contradiction
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a ha yes
    cases e : testForms f (addBits a k) with
    | true => rfl
    | false => exact False.elim (no ⟨a,ha,yes,by rwa [translate_formula_exact]⟩)

end PvsNP.CNF.Affine.Fourier
