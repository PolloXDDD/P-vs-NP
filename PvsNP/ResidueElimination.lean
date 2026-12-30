import PvsNP.ResidueTable

/-! Exact summation over Boolean assignments, using finite-scope
factor contraction. Every step preserves the count modulo p. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open InterfaceTable (AgreeOn decode_map clauseScope clauseTest clauseTest_congr)
open VariableElimination (override)
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator indicator_and total total_add total_congr)
open BooleanPolynomial (Congruent congr_add cubeCount Bounded formulaSat litSat)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)
open BooleanPolynomial (cubeCount_nonneg cubeCount_sat total_indicator_bound)

def sumVars : List Nat → (Assignment → Int) → Assignment → Int
  | [],f,a => f a
  | x::xs,f,a => sumVars xs (fun b => f (override b x false)+f (override b x true)) a

theorem sum_vars_congr {p : Int} (xs : List Nat) {f g : Assignment → Int}
    (h : ∀ a,Congruent p (f a) (g a)) (a : Assignment) :
    Congruent p (sumVars xs f a) (sumVars xs g a) := by
  induction xs generalizing f g with
  | nil => exact h a
  | cons x xs ih => exact ih (fun b => congr_add (h (override b x false)) (h (override b x true)))

theorem eliminate_exact (p : Int) (xs : List Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (eliminate p xs fs) a) (sumVars xs (product fs) a) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (step p x fs)).trans (sum_vars_congr xs (step_exact p x fs) a)

def assignWord : List Nat → Bits → Assignment → Assignment
  | x::xs,b::bs,a => override (assignWord xs bs a) x b
  | _,_,a => a

theorem sum_vars_total (xs : List Nat) (f : Assignment → Int) (a : Assignment) :
    sumVars xs f a=total xs.length (fun w => f (assignWord xs w a)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumVars,ih,total,List.length_cons,total_add,assignWord]

theorem assign_word_agree {xs : List Nat} {w : Bits} (len : w.length=xs.length) (a : Assignment) :
    AgreeOn xs (assignWord xs w a) (InterfaceTable.decode xs w) := by
  induction xs generalizing w with
  | nil => intro i hi; contradiction
  | cons x xs ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      intro i hi
      by_cases eq : i=x
      · subst i; simp [assignWord,InterfaceTable.decode,override]
      · have ht : i∈xs := by simpa [eq] using hi
        have ll : w.length=xs.length := by simpa using len
        simp [assignWord,InterfaceTable.decode,override,eq,ih ll i ht]

/-- Input clauses stay compact. Only a contracted boundary needs
an explicit residue table. -/
def clauseFactor (c : Clause) : Factor := ⟨clauseScope c,[],some c⟩

theorem clause_factor_exact (c : Clause) (a : Assignment) :
    (clauseFactor c).value a=indicator (clauseTest c a) :=
  congrArg indicator (clauseTest_congr (decode_map (clauseScope c) a))

def compile (f : Formula) : List Factor := f.map clauseFactor

theorem compile_product (f : Formula) (a : Assignment) :
    product (compile f) a=indicator (f.all fun c => clauseTest c a) := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (clauseFactor c).value a*product (compile cs) a=indicator (clauseTest c a && cs.all (fun c => clauseTest c a))
    rw [clause_factor_exact,ih,indicator_and]

theorem clause_scope_bound {n : Nat} {f : Formula} (h : Bounded n f) {c : Clause} (hc : c∈f) :
    ∀ i∈clauseScope c,i∈List.range n := by
  intro i hi
  obtain ⟨l,hl,e⟩ := List.mem_map.mp (by simpa [clauseScope] using hi)
  subst i
  exact List.mem_range.mpr (h c hc l hl)

theorem clauseTests_congr {f : Formula} {n : Nat} {a b : Assignment} (h : Bounded n f)
    (ag : AgreeOn (List.range n) a b) :
    (f.all fun c => clauseTest c a)=(f.all fun c => clauseTest c b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro yes c hc
  · rw [←clauseTest_congr (fun i hi => ag i (clause_scope_bound h hc i hi))]
    exact yes c hc
  · rw [clauseTest_congr (fun i hi => ag i (clause_scope_bound h hc i hi))]
    exact yes c hc

theorem decoded_clause_test {n : Nat} {f : Formula} {w : Bits} (h : Bounded n f) (len : w.length=n) :
    (f.all fun c => clauseTest c (InterfaceTable.decode (List.range n) w))=formulaSat w f := by
  let a := InterfaceTable.decode (List.range n) w
  have enc : (List.range n).map a=w :=
    DecisionDiagram.encode_decode List.nodup_range (by simpa using len)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,formulaSat]
  constructor <;> intro yes c hc
  · obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (yes c hc)
    have e : w[l.index]?=some (a l.index) := by
      rw [←enc,List.getElem?_eq_getElem (by simpa using h c hc l hl)]
      simp
    exact List.any_eq_true.mpr ⟨l,hl,by simpa [litSat,e] using eq⟩
  · obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (yes c hc)
    have e : w[l.index]?=some (a l.index) := by
      rw [←enc,List.getElem?_eq_getElem (by simpa using h c hc l hl)]
      simp
    exact List.any_eq_true.mpr ⟨l,hl,by simpa [litSat,e] using eq⟩

theorem sum_compile_count {n : Nat} {f : Formula} (h : Bounded n f) (a : Assignment) :
    sumVars (List.range n) (product (compile f)) a=cubeCount n f := by
  rw [sum_vars_total,cubeCount]
  simp only [List.length_range]
  apply total_congr
  intro w len
  rw [compile_product,clauseTests_congr h (assign_word_agree (by simpa using len) a),
    decoded_clause_test h len]

def count (p : Int) (n : Nat) (f : Formula) : Int :=
  modProduct p (eliminate p (List.range n) (compile f)) (fun _ => false)

theorem count_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    count p n f=cubeCount n f%p := by
  unfold count
  rw [mod_product_exact,←sum_compile_count h (fun _ => false)]
  exact eliminate_exact p _ _ _

def sat (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => count (smallModulus n i) n f != 0)

theorem sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    sat n f=true ↔ Satisfiable f := by
  unfold sat
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,count_exact h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem sat_all (f : Formula) :
    sat (formulaCode f).length f=true ↔ Satisfiable f :=
  sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.ResidueTable
