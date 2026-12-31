import PvsNP.ResolutionLanguage
import PvsNP.ResolutionDAGBounds

/-! A resolution database with fixed-width Boolean rows. Each
variable has one presence bit per sign. Repeated literals and
clause order cannot inflate the row. This checker uses the same
numbered proof steps, but does not need a raw clause-width cap. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Mask
open VariableElimination (has strip resolve)
open BooleanPolynomial (Bounded)

abbrev Row := List (Bool × Bool)
abbrev DB := List Row

def encodeRow (n : Nat) (c : Clause) : Row :=
  (List.range n).map fun i => (has i true c,has i false c)

def entry (r : Row) (i : Nat) : Bool × Bool := r[i]?.getD (false,false)

def hasBit (r : Row) (i : Nat) (b : Bool) : Bool :=
  if b then (entry r i).1 else (entry r i).2

@[simp] theorem row_length (n : Nat) (c : Clause) : (encodeRow n c).length=n := by simp [encodeRow]

theorem row_entry (n i : Nat) (c : Clause) (h : i<n) :
    entry (encodeRow n c) i=(has i true c,has i false c) := by
  simp [entry,encodeRow,h]

theorem row_has (n i : Nat) (b : Bool) (c : Clause) (h : i<n) :
    hasBit (encodeRow n c) i b=has i b c := by
  rw [hasBit,row_entry n i c h]
  cases b <;> rfl

theorem bounded_has (n i : Nat) (b : Bool) (c : Clause)
    (fit : ∀ l∈c,l.index<n) (h : n≤i) : has i b c=false := by
  apply (VariableElimination.has_false _ _ _).mpr
  rintro ⟨l,hl,eq,_⟩
  have lt := fit l hl
  omega

def validRow (x : Nat) (p n : Row) : Bool :=
  hasBit p x true && !hasBit p x false && hasBit n x false && !hasBit n x true

def join (a b : Bool × Bool) : Bool × Bool := (a.1||b.1,a.2||b.2)

def rowResolve (width x : Nat) (p n : Row) : Row :=
  (List.range width).map fun i => if i=x then (false,false) else join (entry p i) (entry n i)

theorem has_strip_eq (i x : Nat) (b : Bool) (c : Clause) :
    has i b (strip x c)=if i=x then false else has i b c := by
  by_cases h : i=x
  · subst i
    simp only [ite_true]
    apply (VariableElimination.has_false _ _ _).mpr
    rintro ⟨l,hl,eq,_⟩
    have r := (List.mem_filter.mp hl).2
    simp [eq] at r
  · rw [ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    rw [VariableElimination.has_exact,VariableElimination.has_exact]
    constructor
    · rintro ⟨l,hl,e,bv⟩
      exact ⟨l,(List.mem_filter.mp hl).1,e,bv⟩
    · rintro ⟨l,hl,e,bv⟩
      exact ⟨l,List.mem_filter.mpr ⟨hl,by simp [e,h]⟩,e,bv⟩

theorem has_append (i : Nat) (b : Bool) (p n : Clause) :
    has i b (p++n)=(has i b p||has i b n) := by simp [has,List.any_append]

theorem resolve_entry (i x : Nat) (b : Bool) (p n : Clause) :
    has i b (resolve x p n)=if i=x then false else (has i b p||has i b n) := by
  rw [resolve,has_append,has_strip_eq,has_strip_eq]
  split <;> rfl

theorem row_resolve (width x : Nat) (p n : Clause) :
    rowResolve width x (encodeRow width p) (encodeRow width n)=encodeRow width (resolve x p n) := by
  unfold rowResolve encodeRow
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  change (if i=x then (false,false) else join (entry (encodeRow width p) i) (entry (encodeRow width n) i))=_
  rw [row_entry width i p lt,row_entry width i n lt,resolve_entry,resolve_entry]
  by_cases h : i=x <;> simp [h,join]

theorem valid_row (width x : Nat) (p n : Clause)
    (hp : ∀ l∈p,l.index<width) :
    validRow x (encodeRow width p) (encodeRow width n)=ResolutionProof.valid x p n := by
  by_cases h : x<width
  · simp [validRow,ResolutionProof.valid,row_has width x _ _ h]
  · have e := bounded_has width x true p hp (by omega)
    have z : entry (encodeRow width p) x=(false,false) := by
      unfold entry
      rw [List.getElem?_eq_none (by rw [row_length]; omega)]
      rfl
    simp [validRow,hasBit,z,ResolutionProof.valid,e]

def step (width : Nat) (db : DB) (s : Step) : Option DB := do
  let p ← db[s.pos]?
  let n ← db[s.neg]?
  if validRow s.pivot p n then some (db++[rowResolve width s.pivot p n]) else none

def run (width : Nat) : DB → List Step → Option DB
  | db,[] => some db
  | db,s::ss => (step width db s).bind fun g => run width g ss

theorem step_exact (width : Nat) (f : Formula) (s : Step) (fit : Bounded width f) :
    step width (f.map (encodeRow width)) s=
      (ResolutionProof.step f s).map (List.map (encodeRow width)) := by
  unfold step ResolutionProof.step
  simp only [List.getElem?_map]
  cases ep : f[s.pos]? with
  | none => rfl
  | some p =>
    cases en : f[s.neg]? with
    | none => rfl
    | some n =>
      have hp := fit p (List.mem_of_getElem? ep)
      simp [valid_row width s.pivot p n hp,row_resolve,List.map_append]

theorem step_bounded {width : Nat} {f g : Formula} {s : Step}
    (h : ResolutionProof.step f s=some g) (fit : Bounded width f) : Bounded width g := by
  obtain ⟨p,n,hp,hn,_,rfl⟩ := step_spec h
  intro c hc l hl
  rcases List.mem_append.mp hc with hc|hc
  · exact fit c hc l hl
  · simp at hc
    subst c
    rcases List.mem_append.mp hl with hl|hl
    · exact fit p (List.mem_of_getElem? hp) l (List.mem_filter.mp hl).1
    · exact fit n (List.mem_of_getElem? hn) l (List.mem_filter.mp hl).1

theorem run_exact (width : Nat) (f : Formula) (ss : List Step) (fit : Bounded width f) :
    run width (f.map (encodeRow width)) ss=
      (ResolutionProof.run f ss).map (List.map (encodeRow width)) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    rw [run,ResolutionProof.run,step_exact width f s fit]
    cases e : ResolutionProof.step f s with
    | none => rfl
    | some g => exact ih g (step_bounded e fit)

def emptyRow (r : Row) : Bool := r.all (fun p => !p.1 && !p.2)

theorem empty_encode (width : Nat) (c : Clause) (fit : ∀ l∈c,l.index<width) :
    emptyRow (encodeRow width c)=c.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  rw [List.isEmpty_iff]
  constructor
  · intro h
    cases c with
    | nil => rfl
    | cons l ls =>
      have lt := fit l (by simp)
      have hp : (has l.index true (l::ls),has l.index false (l::ls))∈encodeRow width (l::ls) :=
        List.mem_map.mpr ⟨l.index,List.mem_range.mpr lt,rfl⟩
      have e := List.all_eq_true.mp h _ hp
      cases sign : l.positive
      · have z := (VariableElimination.has_exact l.index false (l::ls)).mpr ⟨l,by simp,rfl,sign⟩
        simp [z] at e
      · have z := (VariableElimination.has_exact l.index true (l::ls)).mpr ⟨l,by simp,rfl,sign⟩
        simp [z] at e
  · intro h
    subst c
    simp [emptyRow,encodeRow,has,List.all_map,Function.comp_def]

theorem run_bounded {width : Nat} {f g : Formula} {ss : List Step}
    (h : ResolutionProof.run f ss=some g) (fit : Bounded width f) : Bounded width g := by
  induction ss generalizing f with
  | nil => simp [ResolutionProof.run] at h; subst g; exact fit
  | cons s ss ih =>
    cases e : ResolutionProof.step f s with
    | none => simp [ResolutionProof.run,e] at h
    | some t =>
      have h' : ResolutionProof.run t ss=some g := by simpa [ResolutionProof.run,e] using h
      exact ih h' (step_bounded e fit)

def verify (width : Nat) (f : Formula) (ss : List Step) : Bool :=
  match run width (f.map (encodeRow width)) ss with
  | none => false
  | some db => db.any emptyRow

theorem verify_exact (width : Nat) (f : Formula) (ss : List Step) (fit : Bounded width f) :
    verify width f ss=ResolutionProof.verify f ss := by
  unfold verify ResolutionProof.verify
  rw [run_exact width f ss fit]
  cases e : ResolutionProof.run f ss with
  | none => rfl
  | some g =>
    have b := run_bounded e fit
    simp only [Option.map_some,List.any_map,Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨c,hc,e⟩ <;> refine ⟨c,hc,?_⟩
    · exact (empty_encode width c (b c hc)).symm.trans e
    · exact (empty_encode width c (b c hc)).trans e

/-- The first unary field is retained for format compatibility.
It no longer bounds raw clause size, because masks are fixed width. -/
def verifyWord (f : Formula) (w : Bits) : Bool :=
  match decodeProof w with
  | none => false
  | some (_,ss) => verify (formulaCode f).length f ss

theorem verify_word_exact (f : Formula) (w : Bits) :
    verifyWord f w=match decodeProof w with
      | none => false
      | some (_,ss) => ResolutionProof.verify f ss := by
  unfold verifyWord
  cases e : decodeProof w with
  | none => rfl
  | some p =>
    obtain ⟨cap,ss⟩ := p
    exact verify_exact _ _ _ (fun _ hc _ hl => lit_lt_formula hc hl)

theorem verify_word_sound {f : Formula} {w : Bits} (h : verifyWord f w=true) : ¬Satisfiable f := by
  rw [verify_word_exact] at h
  cases e : decodeProof w with
  | none => simp [e] at h
  | some p =>
    obtain ⟨cap,ss⟩ := p
    exact sound (by simpa [e] using h)

theorem verify_word_complete {f : Formula} (h : ¬Satisfiable f) :
    ∃ w,verifyWord f w=true := by
  obtain ⟨ss,ok⟩ := complete h
  exact ⟨encodeProof 0 ss,by simp [verify_word_exact,proof_roundtrip,ok]⟩


def verifyComplement (x w : Bits) : Bool :=
  match Decode.decodeFormula x with
  | none => true
  | some f => verifyWord f w

theorem complement_sound {x w : Bits} (h : verifyComplement x w=true) : ¬LanguageOfCNF x := by
  cases e : Decode.decodeFormula x with
  | none =>
    intro sat
    obtain ⟨f,rfl,_⟩ := (language_exact x).mp sat
    rw [Decode.decode_formulaCode] at e
    contradiction
  | some f =>
    have unsat : ¬Satisfiable f := verify_word_sound (by simpa [verifyComplement,e] using h)
    rw [←Decode.decode_sound e,language_iff_sat]
    exact unsat

theorem complement_complete {x : Bits} (h : ¬LanguageOfCNF x) :
    ∃ w,verifyComplement x w=true := by
  cases e : Decode.decodeFormula x with
  | none => exact ⟨[],by simp [verifyComplement,e]⟩
  | some f =>
    rw [←Decode.decode_sound e,language_iff_sat] at h
    obtain ⟨w,ok⟩ := verify_word_complete h
    exact ⟨w,by simp [verifyComplement,e,ok]⟩

theorem complement_iff (x : Bits) :
    (∃ w,verifyComplement x w=true) ↔ ¬LanguageOfCNF x :=
  ⟨fun ⟨_,h⟩ => complement_sound h,complement_complete⟩

end PvsNP.CNF.ResolutionProof.Mask
