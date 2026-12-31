import PvsNP.AffineResidual

/-! Compile Gaussian back substitution into explicit affine forms
in the independent coordinates. Nonlinear clauses can then be tested
without reconstructing all original variables for each free word. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words value)
open Residual (satisfies)

def evalForm (r : Row) (w : Bits) : Bool := Bool.xor r.2 (dot r.1 w)

theorem eval_form_add (r s : Row) (w : Bits) :
    evalForm (addRow r s) w=Bool.xor (evalForm r w) (evalForm s w) := by
  simp only [evalForm,addRow,dot_add]
  cases r.2 <;> cases s.2 <;> cases dot r.1 w <;> cases dot s.1 w <;> decide

def combineForms : Bits → List Row → Row
  | c::cs,r::rs => if c then addRow r (combineForms cs rs) else combineForms cs rs
  | _,_ => ([],false)

theorem combine_forms_eval (cs : Bits) (rs : List Row) (w : Bits) :
    evalForm (combineForms cs rs) w=dot cs (rs.map (fun r => evalForm r w)) := by
  induction cs generalizing rs with
  | nil => cases w <;> rfl
  | cons c cs ih =>
    cases rs with
    | nil => cases w <;> rfl
    | cons r rs =>
      cases c <;> simp [combineForms,dot,ih,eval_form_add]

def shiftForm (r : Row) : Row := (false::r.1,r.2)

theorem shift_form_eval (r : Row) (b : Bool) (w : Bits) :
    evalForm (shiftForm r) (b::w)=evalForm r w := by simp [evalForm,shiftForm,dot]

def Plan.forms : Plan → List Row
  | .done => []
  | .free t => ([true],false)::t.forms.map shiftForm
  | .pivot r t =>
    let tail := t.forms
    let z := combineForms r.1.tail tail
    (z.1,Bool.xor z.2 r.2)::tail

theorem Plan.forms_length (p : Plan) : p.forms.length=p.width := by
  induction p with
  | done => rfl
  | free t ih => simp [Plan.forms,Plan.width,ih]
  | pivot r t ih => simp [Plan.forms,Plan.width,ih]

theorem Plan.forms_eval (p : Plan) (w : Bits) (h : w.length=p.freeCount) :
    p.forms.map (fun r => evalForm r w)=p.run w := by
  induction p generalizing w with
  | done => rfl
  | free t ih =>
    cases w with
    | nil => simp [Plan.freeCount] at h
    | cons b w =>
      have wl : w.length=t.freeCount := by simpa [Plan.freeCount] using h
      simp only [Plan.forms,Plan.run,List.map_cons,List.map_map,Function.comp_def,shift_form_eval]
      rw [ih w wl]
      cases b <;> rfl
  | pivot r t ih =>
    have wl : w.length=t.freeCount := h
    have eq := combine_forms_eval r.1.tail t.forms w
    rw [ih w wl] at eq
    simp only [Plan.forms,Plan.run,List.map_cons,ih w wl]
    congr 1
    unfold evalForm at eq ⊢
    have er : Bool.xor (Bool.xor (combineForms r.1.tail t.forms).2 r.2)
        (dot (combineForms r.1.tail t.forms).1 w)=
        Bool.xor r.2 (Bool.xor (combineForms r.1.tail t.forms).2
          (dot (combineForms r.1.tail t.forms).1 w)) := by
      cases r.2 <;> cases (combineForms r.1.tail t.forms).2 <;>
        cases dot (combineForms r.1.tail t.forms).1 w <;> decide
    rw [er,eq]

theorem combine_forms_bound (cs : Bits) (rs : List Row) (n : Nat)
    (h : ∀ r∈rs,r.1.length≤n) : (combineForms cs rs).1.length≤n := by
  induction cs generalizing rs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    cases rs with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      have tail := ih rs (fun s hs => h s (by simp [hs]))
      cases c
      · exact tail
      · change (addBits r.1 (combineForms cs rs).1).length≤n
        rw [add_bits_length]
        exact Nat.max_le.mpr ⟨h r (by simp),tail⟩

theorem Plan.forms_bound (p : Plan) : ∀ r∈p.forms,r.1.length≤p.freeCount := by
  induction p with
  | done => simp [Plan.forms]
  | free t ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · simp [Plan.freeCount]
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
      have e := ih s hs
      simp [shiftForm,Plan.freeCount]
      omega
  | pivot r t ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hm
    · exact combine_forms_bound _ _ _ ih
    · exact ih s hm

abbrev FormLiteral := Row × Bool
abbrev FormCNF := List (List FormLiteral)

def formAt (fs : List Row) (i : Nat) : Row := fs[i]?.getD ([],false)

def compileForms (fs : List Row) (f : Formula) : FormCNF :=
  f.map fun c => c.map fun l => (formAt fs l.index,l.positive)

def testForms (f : FormCNF) (w : Bits) : Bool :=
  f.all fun c => c.any fun l => evalForm l.1 w==l.2

theorem value_form_at (fs : List Row) (w : Bits) (i : Nat) :
    value (fs.map (fun r => evalForm r w)) i=evalForm (formAt fs i) w := by
  unfold value formAt
  rw [List.getElem?_map]
  cases e : fs[i]?
  · cases w <;> rfl
  · rfl

theorem test_forms_exact (fs : List Row) (f : Formula) (w : Bits) :
    testForms (compileForms fs f) w=test f (value (fs.map fun r => evalForm r w)) := by
  simp [testForms,compileForms,test,InterfaceTable.clauseTest,List.all_map,List.any_map,
    Function.comp_def,value_form_at]

def searchForms (cap n : Nat) (p : Plan) (f : Formula) : Bool :=
  let g := compileForms p.forms (nonlinear cap n f)
  (words p.freeCount).any fun w => testForms g w

theorem search_forms_exact (cap n : Nat) (p : Plan) (f : Formula) :
    searchForms cap n p f=searchResidual cap n p f := by
  apply Bool.eq_iff_iff.mpr
  simp only [searchForms,searchResidual,List.any_eq_true]
  constructor <;> rintro ⟨w,hw,h⟩ <;> refine ⟨w,hw,?_⟩
  · rwa [test_forms_exact,p.forms_eval w (ParityProjection.word_length hw)] at h
  · rwa [test_forms_exact,p.forms_eval w (ParityProjection.word_length hw)]

theorem search_forms_sat {cap n : Nat} {f : Formula} {p : Plan}
    (h : BooleanPolynomial.Bounded n f) (e : buildPlan n (extract cap n f)=some p) :
    searchForms cap n p f=true ↔ Satisfiable f := by
  rw [search_forms_exact,search_residual_exact e]
  exact search_plan_exact h e

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

def formSAT (cap budget n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    let g := compileForms p.forms (nonlinear cap n f)
    if testForms g (List.replicate p.freeCount false) then true else
      if p.freeCount≤budget then
        (ParityProjection.words p.freeCount).any fun w => testForms g w
      else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f

theorem Plan.run_zero (p : Plan) :
    p.run (List.replicate p.freeCount false)=p.run [] := by
  induction p with
  | done => rfl
  | free t ih => simp [Plan.run,Plan.freeCount,List.replicate_succ,ih]
  | pivot r t ih => simp [Plan.run,Plan.freeCount,ih]

theorem form_sat_exact (cap budget n : Nat) (f : Formula) :
    formSAT cap budget n f=residualSAT cap budget n f := by
  unfold formSAT residualSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if testForms (compileForms p.forms (nonlinear cap n f)) (List.replicate p.freeCount false) then true else
        if p.freeCount≤budget then searchForms cap n p f
        else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)=
        (if test (nonlinear cap n f) (ParityProjection.value (p.run [])) then true else
        if p.freeCount≤budget then searchResidual cap n p f
        else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)
      rw [test_forms_exact,p.forms_eval _ (by simp),p.run_zero,search_forms_exact]

def decideForms (cap budget : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  formSAT cap budget (compactNames g).length (compactCNF g)

theorem decide_forms_correct (cap budget : Nat) (f : Formula) :
    decideForms cap budget f=true ↔ Satisfiable f := by
  unfold decideForms
  rw [form_sat_exact]
  exact decide_residual_correct cap budget f

end PvsNP.CNF.Affine
