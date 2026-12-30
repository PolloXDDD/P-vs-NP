import PvsNP.ControlSymmetry

/-! Concrete uniform orbit reductions for the search. No restriction
    is imposed after an earlier assignment has broken the symmetry. -/
set_option autoImplicit false
namespace PvsNP.ControlSymmetry
open TrialNormal (Instruction)
open SynthesisTable PartialControl
open RowCNF (symbolIndex symbolOf)

theorem identity_neutral {q : Nat} (p : Partial q) : Neutral (identity q false false) p := by
  intro k i _
  constructor
  · obtain ⟨s,a,d⟩ := k
    simp [preKey,identity,flipSymbol]
  · cases e : decode i <;> rfl

theorem identity_key {q : Nat} (k : Key q) : preKey (identity q false false) k=k := by
  obtain ⟨s,a,d⟩ := k
  simp [preKey,identity,flipSymbol]

theorem identity_instruction {q : Nat} (a : Instruction q) :
    instruction (identity q false false) a=a := by cases a <;> rfl

def colorFree {q : Nat} : Instruction q → Prop
  | .halt _ => True
  | .step _ b _ _ => b=none

def colorAllowed {q : Nat} : Instruction q → Prop
  | .halt _ => True
  | .step _ b _ _ => b≠some true

def colorNeutral {q : Nat} (p : Partial q) : Prop :=
  ∀ k i, p k=some i → symbolOf k.2.2=none ∧ colorFree (decode i)

theorem color_key {q : Nat} (k : Key q) (blank : symbolOf k.2.2=none) :
    preKey (identity q true false) k=k := by
  obtain ⟨s,a,d⟩ := k
  have sym : symbolOf d=none := blank
  have dz : d=0 := by
    have h := congrArg symbolIndex sym
    rw [RowCNF.symbolIndex_of] at h
    exact h
  subst d
  rfl

theorem color_neutral {q : Nat} {p : Partial q} (h : colorNeutral p) :
    Neutral (identity q true false) p := by
  intro k i hi
  obtain ⟨blank,free⟩ := h k i hi
  refine ⟨color_key k blank,?_⟩
  cases e : decode i with
  | halt b => rfl
  | step s b a d =>
    have bz : b=none := by simpa [e,colorFree] using free
    subst b
    rfl

theorem refutes_color {q : Nat} (hq : 0<q) {p : Partial q} {ss : List SynthesisSamples.Sample}
    (k : Key q) (blank : symbolOf k.2.2=none) (h : colorNeutral p)
    (branches : ∀ i, colorAllowed (decode i) → Refutes hq (fill p k i) ss) :
    Refutes hq p ss := by
  apply refutes_orbit hq k colorAllowed _ branches
  intro i
  cases e : decode i with
  | halt v => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,colorAllowed]⟩
  | step s b a d =>
    cases b with
    | none => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,colorAllowed]⟩
    | some b => cases b with
      | false => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,colorAllowed,identity,flipSymbol]⟩
      | true => exact ⟨identity q true false,color_neutral h,color_key k blank,by simp [instruction,colorAllowed,identity,flipSymbol]⟩

def reflectFree {q : Nat} : Instruction q → Prop
  | .halt _ => True
  | .step _ _ _ .stay => True
  | _ => False

def reflectAllowed {q : Nat} : Instruction q → Prop
  | .step _ _ _ .left => False
  | _ => True

def reflectNeutral {q : Nat} (p : Partial q) : Prop :=
  ∀ k i, p k=some i → reflectFree (decode i)

theorem reflect_key {q : Nat} (k : Key q) : preKey (identity q false true) k=k := by
  obtain ⟨s,a,d⟩ := k
  simp [preKey,identity,flipSymbol]

theorem reflect_neutral {q : Nat} {p : Partial q} (h : reflectNeutral p) :
    Neutral (identity q false true) p := by
  intro k i hi
  refine ⟨reflect_key k,?_⟩
  have free := h k i hi
  cases e : decode i with
  | halt b => rfl
  | step s b a d =>
    cases d <;> simp [e,reflectFree] at free
    rfl

theorem refutes_reflect {q : Nat} (hq : 0<q) {p : Partial q} {ss : List SynthesisSamples.Sample}
    (k : Key q) (h : reflectNeutral p)
    (branches : ∀ i, reflectAllowed (decode i) → Refutes hq (fill p k i) ss) :
    Refutes hq p ss := by
  apply refutes_orbit hq k reflectAllowed _ branches
  intro i
  cases e : decode i with
  | halt v => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,reflectAllowed]⟩
  | step s b a d =>
    cases d with
    | left => exact ⟨identity q false true,reflect_neutral h,reflect_key k,by simp [instruction,reflectAllowed,identity,move]⟩
    | stay => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,reflectAllowed,identity,move]⟩
    | right => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,reflectAllowed,identity,move]⟩


/-- New state numbers are interchangeable as long as all earlier keys
    and their target states lie in the already named prefix. -/
def stateFree {q : Nat} (next : Fin q) : Instruction q → Prop
  | .halt _ => True
  | .step s _ _ _ => s.val<next.val

def stateAllowed {q : Nat} (next : Fin q) : Instruction q → Prop
  | .halt _ => True
  | .step s _ _ _ => s.val≤next.val

def stateNeutral {q : Nat} (p : Partial q) (next : Fin q) : Prop :=
  ∀ k i, p k=some i → k.1.val<next.val ∧ stateFree next (decode i)

theorem swap_below {q : Nat} (a b s : Fin q) (ha : s.val<a.val) (hb : s.val<b.val) :
    TrialNormal.swap a b s=s := by
  have na : s≠a := fun h => by subst s; omega
  have nb : s≠b := fun h => by subst s; omega
  simp [TrialNormal.swap,na,nb]

def stateSwap {q : Nat} (a b : Fin q) (ha : 0<a.val) (hb : 0<b.val) : Symmetry q :=
  ⟨TrialNormal.swap a b,TrialNormal.swap a b,TrialNormal.swap_twice a b,
    TrialNormal.swap_twice a b,fun s hs => swap_below a b s (by omega) (by omega),false,false⟩

theorem swap_key {q : Nat} (a b : Fin q) (ha : 0<a.val) (hb : 0<b.val)
    (k : Key q) (la : k.1.val<a.val) (lb : k.1.val<b.val) :
    preKey (stateSwap a b ha hb) k=k := by
  obtain ⟨s,x,d⟩ := k
  simp [preKey,stateSwap,flipSymbol,swap_below a b s la lb]

theorem swap_neutral {q : Nat} {p : Partial q} (next a : Fin q)
    (hn : 0<next.val) (le : next.val≤a.val) (h : stateNeutral p next) :
    Neutral (stateSwap a next (by omega) hn) p := by
  intro k i hi
  obtain ⟨lk,free⟩ := h k i hi
  refine ⟨swap_key a next (by omega) hn k (by omega) lk,?_⟩
  cases e : decode i with
  | halt b => rfl
  | step s b x d =>
    have ls : s.val<next.val := by simpa [e,stateFree] using free
    simp [instruction,stateSwap,flipSymbol,move,swap_below a next s (by omega) ls]

theorem swap_target {q : Nat} (a b : Fin q) : TrialNormal.swap a b a=b := by
  simp [TrialNormal.swap]

theorem refutes_fresh_state {q : Nat} (hq : 0<q) {p : Partial q} {ss : List SynthesisSamples.Sample}
    (k : Key q) (next : Fin q) (hn : 0<next.val) (lk : k.1.val<next.val)
    (h : stateNeutral p next)
    (branches : ∀ i, stateAllowed next (decode i) → Refutes hq (fill p k i) ss) :
    Refutes hq p ss := by
  apply refutes_orbit hq k (stateAllowed next) _ branches
  intro i
  cases e : decode i with
  | halt v => exact ⟨identity q false false,identity_neutral p,identity_key k,by simp [instruction,stateAllowed]⟩
  | step s b a d =>
    by_cases le : s.val≤next.val
    · exact ⟨identity q false false,identity_neutral p,identity_key k,by simpa [instruction,identity,stateAllowed] using le⟩
    · have ge : next.val≤s.val := by omega
      refine ⟨stateSwap s next (by omega) hn,swap_neutral next s hn ge h,
        swap_key s next (by omega) hn k (by omega) lk,?_⟩
      simp [instruction,stateSwap,stateAllowed,swap_target]

end PvsNP.ControlSymmetry
