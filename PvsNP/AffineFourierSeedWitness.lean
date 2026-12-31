import PvsNP.AffineFourierDenseReduction

/-! Construct a model by following one positive-count seed branch.
Each variable needs just one exact count query after the initial
decision; the full complexity of a query is deliberately separate. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def fixLiteral (b : Bool) (l : FormLiteral) : FormLiteral :=
  match l.1.1 with
  | [] => l
  | c::cs => ((cs,Bool.xor l.1.2 (c && b)),l.2)

def fixHead (b : Bool) (f : FormCNF) : FormCNF :=
  f.map fun c => c.map (fixLiteral b)

theorem fix_literal_exact (b : Bool) (l : FormLiteral) (a : Bits) :
    evalForm (fixLiteral b l).1 a=evalForm l.1 (b::a) ∧
      (fixLiteral b l).2=l.2 := by
  obtain ⟨⟨cs,r⟩,v⟩ := l
  cases cs with
  | nil => simp [fixLiteral,evalForm,dot]
  | cons c cs =>
    simp only [fixLiteral,evalForm,dot,and_true]
    cases r <;> cases c <;> cases b <;> cases dot cs a <;> rfl

theorem fix_head_exact (b : Bool) (f : FormCNF) (a : Bits) :
    testForms (fixHead b f) a=testForms f (b::a) := by
  have e : ∀ l,(fixLiteral b l).2=l.2 := fun l => (fix_literal_exact b l a).2
  simp [testForms,fixHead,List.all_map,List.any_map,Function.comp_def,fix_literal_exact,e]

theorem fix_head_bounded {n : Nat} {f : FormCNF} (hf : FormBounded (n+1) f) (b : Bool) :
    FormBounded n (fixHead b f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  have bound := hf d hd u hu
  obtain ⟨⟨cs,r⟩,v⟩ := u
  cases cs with
  | nil => exact Nat.zero_le _
  | cons c cs => exact Nat.le_of_succ_le_succ bound

theorem fix_head_count {n : Nat} {f : FormCNF} (hf : FormBounded (n+1) f) :
    countForms (n+1) [] f=countForms n [] (fixHead false f)+countForms n [] (fixHead true f) := by
  rw [count_forms_exact (by intro r h; contradiction) hf,
    count_forms_exact (by intro r h; contradiction) (fix_head_bounded hf false),
    count_forms_exact (by intro r h; contradiction) (fix_head_bounded hf true)]
  simp [accepted,systemTest,words,List.filter_append,List.length_append,List.filter_map,fix_head_exact,Function.comp_def]

def branchFormula (n : Nat) (b : Bool) (f : FormCNF) : FormCNF :=
  reducedFormula n (fixHead b f)

theorem branch_bounded {n : Nat} {f : FormCNF} (hf : FormBounded (n+1) f) (b : Bool) :
    FormBounded n (branchFormula n b f) :=
  reduced_formula_bounded (fix_head_bounded hf b)

theorem branch_exact {n : Nat} {f : FormCNF} (hf : FormBounded (n+1) f)
    (b : Bool) {a : Bits} (len : a.length=n) :
    testForms (branchFormula n b f) a=testForms f (b::a) := by
  rw [branchFormula,reduced_formula_exact (fix_head_bounded hf b) len,fix_head_exact]

theorem branch_count {n : Nat} {f : FormCNF} (hf : FormBounded (n+1) f) :
    countForms (n+1) [] f=countForms n [] (branchFormula n false f)+
      countForms n [] (branchFormula n true f) := by
  unfold branchFormula
  rw [reduced_formula_count (fix_head_bounded hf false),
    reduced_formula_count (fix_head_bounded hf true),fix_head_count hf]

/-- The caller has a positive count. Query only the false branch;
when it is empty the complementary true branch is positive. -/
def chooseSeed : Nat → FormCNF → Bits
  | 0,_ => []
  | n+1,f =>
    let a := branchFormula n false f
    if cachedCount n [] a>0 then false::chooseSeed n a
    else true::chooseSeed n (branchFormula n true f)

theorem choose_seed_length (n : Nat) (f : FormCNF) : (chooseSeed n f).length=n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [chooseSeed]
    split <;> simp [ih]

theorem choose_seed_sound {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (pos : 0<countForms n [] f) : testForms f (chooseSeed n f)=true := by
  induction n generalizing f with
  | zero =>
    rw [count_forms_exact (by intro r h; contradiction) hf] at pos
    change testForms f []=true
    cases e : testForms f []
    · simp [accepted,words,systemTest,e] at pos
    · rfl
  | succ n ih =>
    have e := branch_count hf
    simp only [chooseSeed]
    split
    next yes =>
      rw [cached_count_exact (by intro r h; contradiction) (branch_bounded hf false)] at yes
      change (0:Int)<(↑(countForms n [] (branchFormula n false f)):Int) at yes
      have p : 0<countForms n [] (branchFormula n false f) := by omega
      rw [←branch_exact hf false (choose_seed_length n _)]
      exact ih (branch_bounded hf false) p
    next no =>
      rw [cached_count_exact (by intro r h; contradiction) (branch_bounded hf false)] at no
      change ¬ (0:Int)<(↑(countForms n [] (branchFormula n false f)):Int) at no
      have p : 0<countForms n [] (branchFormula n true f) := by omega
      rw [←branch_exact hf true (choose_seed_length n _)]
      exact ih (branch_bounded hf true) p

def findSeed (n : Nat) (f : FormCNF) : Option Bits :=
  if cachedCount n [] f>0 then some (chooseSeed n f) else none

theorem find_seed_sound {n : Nat} {f : FormCNF} {w : Bits}
    (hf : FormBounded n f) (e : findSeed n f=some w) :
    w.length=n ∧ testForms f w=true := by
  unfold findSeed at e
  split at e
  · next yes =>
    cases e
    rw [cached_count_exact (by intro r h; contradiction) hf] at yes
    change (0:Int)<(↑(countForms n [] f):Int) at yes
    exact ⟨choose_seed_length n f,choose_seed_sound hf (by omega)⟩
  · contradiction

theorem find_seed_complete {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (pos : 0<countForms n [] f) : ∃ w,findSeed n f=some w := by
  unfold findSeed
  rw [cached_count_exact (by intro r h; contradiction) hf]
  simp [pos]

theorem find_seed_none {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (e : findSeed n f=none) : countForms n [] f=0 := by
  by_cases pos : 0<countForms n [] f
  · obtain ⟨w,hw⟩ := find_seed_complete hf pos
    rw [e] at hw
    contradiction
  · omega

/-- Structural cost in exact-count queries, not bit operations. -/
def seedQueries : Nat → FormCNF → Nat
  | 0,_ => 0
  | n+1,f =>
    let a := branchFormula n false f
    1+if cachedCount n [] a>0 then seedQueries n a
    else seedQueries n (branchFormula n true f)

theorem seed_queries_exact (n : Nat) (f : FormCNF) : seedQueries n f=n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [seedQueries]
    split <;> rw [ih] <;> omega

end PvsNP.CNF.Affine.Fourier
