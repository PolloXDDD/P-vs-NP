import PvsNP.AffineFourierPeriodQueries

/-! A small explicit CNF family realizes each one-dimensional period
space. Ordinary coordinate literals suffice; no spectral expansion or
hidden oracle definition is used to produce the predicates. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def pointFormula : Bits → FormCNF
  | [] => []
  | b::v => [[(([true],false),b)]] ++ (pointFormula v).map (List.map shiftGateLiteral)

theorem point_formula_length (v : Bits) : (pointFormula v).length=v.length := by
  induction v <;> simp_all [pointFormula]

theorem point_formula_bounded (v : Bits) : FormBounded v.length (pointFormula v) := by
  induction v with
  | nil => intro c hc; contradiction
  | cons b v ih =>
    intro c hc l hl
    rcases List.mem_append.mp hc with hc | hc
    · simp at hc
      subst c
      simp at hl
      subst l
      simp
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      exact Nat.succ_le_succ (ih d hd u hu)

theorem point_formula_test {v a : Bits} (h : a.length=v.length) :
    testForms (pointFormula v) a=(a==v) := by
  induction v generalizing a with
  | nil =>
    have e : a=[] := List.length_eq_zero_iff.mp h
    subst a
    rfl
  | cons b v ih =>
    cases a with
    | nil => simp at h
    | cons c a =>
      have len : a.length=v.length := by simpa using h
      have e : testForms (pointFormula (b::v)) (c::a)=
          ((c==b) && testForms (pointFormula v) a) := by
        simp [pointFormula,testForms,List.all_map,List.any_map,Function.comp_def,shiftGateLiteral,evalForm,dot_cons,dot]
      rw [e,ih len]
      cases b <;> cases c <;> simp

def orFormula (f g : FormCNF) : FormCNF :=
  f.flatMap fun c => g.map (fun d => c++d)

theorem or_clause_formula_test (c : List FormLiteral) (g : FormCNF) (a : Bits) :
    testForms (g.map (fun d => c++d)) a=(formClauseTest c a || testForms g a) := by
  induction g with
  | nil => simp [testForms]
  | cons d ds ih =>
    change ((c++d).any (fun l => evalForm l.1 a==l.2) &&
      testForms (ds.map (fun d => c++d)) a)=_
    rw [List.any_append,ih]
    change ((formClauseTest c a || formClauseTest d a) &&
      (formClauseTest c a || testForms ds a))=
      (formClauseTest c a || (formClauseTest d a && testForms ds a))
    cases formClauseTest c a <;> cases formClauseTest d a <;> cases testForms ds a <;> decide

theorem or_formula_test (f g : FormCNF) (a : Bits) :
    testForms (orFormula f g) a=(testForms f a || testForms g a) := by
  induction f with
  | nil => simp [orFormula,testForms]
  | cons c cs ih =>
    change testForms (g.map (fun d => c++d)++orFormula cs g) a=_
    rw [test_forms_append,or_clause_formula_test,ih]
    change ((formClauseTest c a || testForms g a) &&
      (testForms cs a || testForms g a))=((formClauseTest c a && testForms cs a) || testForms g a)
    cases formClauseTest c a <;> cases testForms cs a <;> cases testForms g a <;> decide

theorem or_formula_bounded {n : Nat} {f g : FormCNF} (hf : FormBounded n f) (hg : FormBounded n g) :
    FormBounded n (orFormula f g) := by
  intro c hc l hl
  obtain ⟨u,hu,hd⟩ := List.mem_flatMap.mp hc
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
  exact (List.mem_append.mp hl).elim (hf u hu l) (hg v hv l)

theorem or_formula_length (f g : FormCNF) : (orFormula f g).length=f.length*g.length := by
  induction f with
  | nil => simp [orFormula]
  | cons c cs ih =>
    change (g.map (fun d => c++d)++orFormula cs g).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

def zeroWord (n : Nat) : Bits := List.replicate n false
def zeroPoint (n : Nat) : FormCNF := pointFormula (zeroWord n)
def twoPoint (v : Bits) : FormCNF := orFormula (zeroPoint v.length) (pointFormula v)

theorem zero_point_test {n : Nat} {a : Bits} (ha : a.length=n) :
    testForms (zeroPoint n) a=(a==zeroWord n) :=
  point_formula_test (by simpa [zeroWord] using ha)

theorem two_point_test {v a : Bits} (ha : a.length=v.length) :
    testForms (twoPoint v) a=((a==zeroWord v.length) || (a==v)) := by
  rw [twoPoint,or_formula_test,zero_point_test ha,point_formula_test ha]

theorem two_point_bounded (v : Bits) : FormBounded v.length (twoPoint v) :=
  or_formula_bounded (by simpa [zeroPoint,zeroWord] using point_formula_bounded (zeroWord v.length))
    (point_formula_bounded v)

theorem two_point_length (v : Bits) : (twoPoint v).length=v.length^2 := by
  simp [twoPoint,or_formula_length,zeroPoint,zeroWord,point_formula_length,Nat.pow_two]

theorem add_zero_left (a : Bits) : addBits (zeroWord a.length) a=a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    change addBits (false::zeroWord bs.length) (b::bs)=b::bs
    simp [addBits,ih]

theorem zero_point_period_iff {n : Nat} {k : Bits} (hk : k.length=n) :
    SemanticPeriod n (zeroPoint n) k ↔ k=zeroWord n := by
  constructor
  · intro h
    have e := h.2 (zeroWord n) (by simp [zeroWord])
    have z : addBits (zeroWord n) k=k := by rw [←hk,add_zero_left]
    rw [z,zero_point_test hk,zero_point_test (by simp [zeroWord] : (zeroWord n).length=n)] at e
    simpa using e
  · intro h
    refine ⟨hk,fun a ha => ?_⟩
    rw [h,←ha]
    exact congrArg (testForms (zeroPoint a.length)) (xor_zero_right a)

theorem add_bits_commute (a b : Bits) : addBits a b=addBits b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [addBits,ih,List.cons.injEq,and_true]
      cases x <;> cases y <;> rfl

theorem two_point_period_iff {v k : Bits} (hk : k.length=v.length) :
    SemanticPeriod v.length (twoPoint v) k ↔ k=zeroWord v.length ∨ k=v := by
  constructor
  · intro h
    have e := h.2 (zeroWord v.length) (by simp [zeroWord])
    have z : addBits (zeroWord v.length) k=k := by rw [←hk,add_zero_left]
    rw [z,two_point_test hk,two_point_test (by simp [zeroWord] : (zeroWord v.length).length=v.length)] at e
    simpa using e
  · intro h
    refine ⟨hk,fun a ha => ?_⟩
    rcases h with h | h
    · rw [h,←ha]
      rw [show addBits a (zeroWord a.length)=a from xor_zero_right a]
    · subst k
      have len : (addBits a v).length=v.length := by rw [add_bits_length,ha,Nat.max_self]
      rw [two_point_test len,two_point_test ha]
      have e₁ : (addBits a v==zeroWord v.length)=(a==v) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact xor_zero_iff ha rfl
      have e₂ : (addBits a v==v)=(a==zeroWord v.length) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro e
          have t := xor_cancel_same ha
          rw [e,xor_self_word] at t
          exact t.symm
        · intro e
          rw [e,add_zero_left]
      rw [e₁,e₂,Bool.or_comm]

end PvsNP.CNF.Affine.Fourier
