import PvsNP.OrbitRules

/-! Executable orbit-aware search. The two independent work-tape
    symmetries can be applied simultaneously, then cease to be used
    when an earlier assigned action distinguishes their choices. -/
set_option autoImplicit false
namespace PvsNP.ControlSymmetry
open TrialNormal (Instruction)
open SynthesisTable PartialControl
open SynthesisSamples
open RowCNF (symbolOf)

def colorCheck {q : Nat} (p : Partial q) : Bool :=
  (keys q).all fun k => match p k with
    | none => true
    | some i => (symbolOf k.2.2).isNone &&
      match decode i with
      | .halt _ => true
      | .step _ b _ _ => b.isNone

def reflectCheck {q : Nat} (p : Partial q) : Bool :=
  (keys q).all fun k => match p k with
    | none => true
    | some i => match decode i with
      | .step _ _ _ .left | .step _ _ _ .right => false
      | _ => true

theorem colorCheck_sound {q : Nat} {p : Partial q} (h : colorCheck p=true) : colorNeutral p := by
  intro k i hi
  have check := List.all_eq_true.mp h k (mem_keys k)
  rw [hi] at check
  cases e : decode i <;> simp_all [colorFree]

theorem reflectCheck_sound {q : Nat} {p : Partial q} (h : reflectCheck p=true) : reflectNeutral p := by
  intro k i hi
  have check := List.all_eq_true.mp h k (mem_keys k)
  rw [hi] at check
  cases e : decode i with
  | halt b => simp [reflectFree]
  | step s b a d => cases d <;> simp_all [reflectFree]

def colorActive {q : Nat} (p : Partial q) (k : Key q) : Bool :=
  colorCheck p && (symbolOf k.2.2).isNone

def badColor {q : Nat} : Instruction q → Bool
  | .step _ (some true) _ _ => true
  | _ => false

def badReflect {q : Nat} : Instruction q → Bool
  | .step _ _ _ .left => true
  | _ => false

def allowed {q : Nat} (p : Partial q) (k : Key q) (a : Instruction q) : Bool :=
  !(colorActive p k && badColor a) && !(reflectCheck p && badReflect a)

theorem identity_key_color {q : Nat} (c r : Bool) (k : Key q)
    (blank : c=true → symbolOf k.2.2=none) : preKey (identity q c r) k=k := by
  cases c
  · obtain ⟨s,a,d⟩ := k
    simp [preKey,identity,flipSymbol]
  · have h := color_key k (blank rfl)
    exact h

theorem neutral_both {q : Nat} (c r : Bool) {p : Partial q}
    (hc : c=true → colorNeutral p) (hr : r=true → reflectNeutral p) :
    Neutral (identity q c r) p := by
  intro k i hi
  refine ⟨identity_key_color c r k (fun e => (hc e k i hi).1),?_⟩
  cases e : decode i with
  | halt b => rfl
  | step s b a d =>
    have bc : c=true → b=none := by
      intro eq
      simpa [colorFree,e] using (hc eq k i hi).2
    have dr : r=true → d=.stay := by
      intro eq
      have free := hr eq k i hi
      cases d <;> simp_all [reflectFree]
    cases c <;> cases r <;> simp_all [instruction,identity,flipSymbol,move]

theorem allowed_cover {q : Nat} (p : Partial q) (k : Key q) (i : Index q) :
    ∃ g : Symmetry q, Neutral g p ∧ preKey g k=k ∧
      allowed p k (instruction g (decode i))=true := by
  let c := colorActive p k && badColor (decode i)
  let r := reflectCheck p && badReflect (decode i)
  have hc : c=true → colorCheck p=true ∧ symbolOf k.2.2=none := by
    intro h
    simp [c,colorActive] at h
    exact ⟨h.1.1,h.1.2⟩
  have hr : r=true → reflectCheck p=true := by
    intro h
    simp [r] at h
    exact h.1
  refine ⟨identity q c r,neutral_both c r (fun h => colorCheck_sound (hc h).1)
    (fun h => reflectCheck_sound (hr h)),identity_key_color c r k (fun h => (hc h).2),?_⟩
  cases e : decode i with
  | halt b => simp [instruction,allowed,badColor,badReflect]
  | step s b a d =>
    cases ec : colorActive p k <;> cases er : reflectCheck p <;>
      cases b <;> cases d <;> simp_all [c,r,allowed,badColor,badReflect,instruction,identity,flipSymbol,move]
    all_goals rename_i bit; cases bit <;> rfl

theorem refutes_allowed {q : Nat} (hq : 0<q) {p : Partial q} {ss : List Sample} (k : Key q)
    (branches : ∀ i, allowed p k (decode i)=true → Refutes hq (fill p k i) ss) : Refutes hq p ss :=
  refutes_orbit hq k (fun a => allowed p k a=true) (allowed_cover p k) branches

def orbitSearch {q : Nat} (hq : 0<q) (ss : List Sample) :
    Nat → Partial q → Bool
  | 0,p => match inspect hq p ss with
    | .pass => true
    | _ => false
  | n+1,p => match inspect hq p ss with
    | .pass => true
    | .fail => false
    | .query k => (List.finRange (actionCount q)).any fun i =>
        allowed p k (decode i) && orbitSearch hq ss n (fill p k i)

theorem orbit_sound {q : Nat} (hq : 0<q) (ss : List Sample) (n : Nat)
    (p : Partial q) (h : orbitSearch hq ss n p=true) :
    ∃ t : Table q, Extends p t ∧ PartialControl.Fits hq t ss := by
  induction n generalizing p with
  | zero =>
    cases e : inspect hq p ss with
    | pass => exact ⟨complete p,complete_extends p,pass_sound hq (complete_extends p) ss e⟩
    | fail => simp [orbitSearch,e] at h
    | query k => simp [orbitSearch,e] at h
  | succ n ih =>
    cases e : inspect hq p ss with
    | pass => exact ⟨complete p,complete_extends p,pass_sound hq (complete_extends p) ss e⟩
    | fail => simp [orbitSearch,e] at h
    | query k =>
      simp only [orbitSearch,e,List.any_eq_true,Bool.and_eq_true] at h
      obtain ⟨i,_,_,hi⟩ := h
      obtain ⟨t,he,hf⟩ := ih (fill p k i) hi
      exact ⟨t,extends_before_fill (inspect_unknown hq ss k e) he,hf⟩

theorem orbit_refute {q : Nat} (hq : 0<q) (ss : List Sample) (n : Nat)
    (p : Partial q) (fuel : (unknowns p).length≤n) (h : orbitSearch hq ss n p=false) :
    Refutes hq p ss := by
  induction n generalizing p with
  | zero =>
    cases e : inspect hq p ss with
    | pass => simp [orbitSearch,e] at h
    | fail => exact refutes_fail hq e
    | query k =>
      have mem := (mem_unknowns p k).mpr (inspect_unknown hq ss k e)
      have pos := List.length_pos_of_mem mem
      omega
  | succ n ih =>
    cases e : inspect hq p ss with
    | pass => simp [orbitSearch,e] at h
    | fail => exact refutes_fail hq e
    | query k =>
      apply refutes_allowed hq k
      intro i ok
      have dec := unknowns_decrease (inspect_unknown hq ss k e) i
      have no : orbitSearch hq ss n (fill p k i)=false := by
        cases yes : orbitSearch hq ss n (fill p k i) with
        | false => rfl
        | true =>
          have hit : orbitSearch hq ss (n+1) p=true := by
            simp only [orbitSearch,e,List.any_eq_true,Bool.and_eq_true]
            exact ⟨i,List.mem_finRange i,ok,yes⟩
          rw [h] at hit
          contradiction
      exact ih _ (by omega) no

def orbitSolve {q : Nat} (hq : 0<q) (ss : List Sample) : Bool :=
  orbitSearch hq ss (9*q) (empty q)

theorem orbitSolve_eq {q : Nat} (hq : 0<q) (ss : List Sample) :
    orbitSolve hq ss=solve hq ss := by
  cases e : orbitSolve hq ss with
  | true =>
    obtain ⟨t,_,fit⟩ := orbit_sound hq ss _ _ e
    exact ((solve_correct hq ss).mpr ⟨t,fit⟩).symm
  | false =>
    have bound := List.length_filter_le (fun k => (empty q k).isNone) (keys q)
    rw [keys_length] at bound
    have no := orbit_refute hq ss _ _ bound e
    cases h : solve hq ss with
    | false => rfl
    | true =>
      obtain ⟨t,fit⟩ := (solve_correct hq ss).mp h
      exact False.elim (no t (fun k i hi => by simp [empty] at hi) fit)

end PvsNP.ControlSymmetry
