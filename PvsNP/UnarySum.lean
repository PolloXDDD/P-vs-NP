import PvsNP.UnaryWeight

/-! Sums of sparse weighted terms. Normalization merges equal keys,
removes neutral factors, and drops identically zero terms. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial (Congruent congr_add congr_mul)
open VariableElimination (override)

abbrev Term := Key × Int
abbrev Sum := List Term

def termValue (t : Term) (a : Assignment) : Int := t.2*product t.1 a
def value : Sum → Assignment → Int
  | [],_ => 0
  | t::ts,a => termValue t a+value ts a

theorem value_append (s t : Sum) (a : Assignment) :
    value (s++t) a=value s a+value t a := by
  induction s with
  | nil => simp [value]
  | cons e es ih => simp only [List.cons_append,value,ih]; omega

def addKey (p : Int) (t : Term) : Sum → Sum
  | [] => [(t.1,t.2%p)]
  | u::us => if u.1=t.1 then (u.1,(u.2+t.2)%p)::us else u::addKey p t us

def consolidate (p : Int) : Sum → Sum
  | [] => []
  | t::ts => addKey p t (consolidate p ts)

theorem add_key_value (p : Int) (t : Term) (s : Sum) (a : Assignment) :
    Congruent p (value (addKey p t s) a) (termValue t a+value s a) := by
  induction s with
  | nil =>
    simp only [addKey,value,termValue,Int.add_zero]
    exact congr_mul (Int.emod_emod _ _) (show Congruent p (product t.1 a) (product t.1 a) from rfl)
  | cons u us ih =>
    unfold addKey
    split
    next eq =>
      simp only [value,termValue]
      have c : Congruent p ((u.2+t.2)%p*product u.1 a) ((u.2+t.2)*product u.1 a) :=
        congr_mul (Int.emod_emod _ _) (show Congruent p (product u.1 a) (product u.1 a) from rfl)
      have d := congr_add c (show Congruent p (value us a) (value us a) from rfl)
      rw [Int.add_mul,eq] at d
      have e : u.2*product t.1 a+t.2*product t.1 a+value us a=
          t.2*product t.1 a+(u.2*product t.1 a+value us a) := by omega
      rw [e] at d
      simpa only [eq] using d
    next ne =>
      simp only [value]
      have c := congr_add (show Congruent p (termValue u a) (termValue u a) from rfl) ih
      have e : termValue u a+(termValue t a+value us a)=termValue t a+(termValue u a+value us a) := by omega
      rw [e] at c
      exact c

theorem consolidate_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (consolidate p s) a) (value s a) := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    exact (add_key_value p t (consolidate p ts) a).trans
      (congr_add (show Congruent p (termValue t a) (termValue t a) from rfl) ih)

def zeroWeight (w : Weight) : Bool := w.lo==0 && w.hi==0
def blocked (s : Key) : Bool := s.any zeroWeight
def live (t : Term) : Bool := t.2!=0 && !blocked t.1

theorem blocked_value {s : Key} (h : blocked s=true) (a : Assignment) : product s a=0 := by
  induction s with
  | nil => contradiction
  | cons w ws ih =>
    have e : zeroWeight w=true ∨ blocked ws=true := by simpa [blocked] using h
    rcases e with e | e
    · have z : w.lo=0 ∧ w.hi=0 := by simpa [zeroWeight] using e
      have wv : w.value a=0 := by unfold Weight.value Weight.atBit; cases a w.index <;> simp [z]
      simp [product,wv]
    · simp [product,ih e]

theorem filter_value (s : Sum) (a : Assignment) : value (s.filter live) a=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    cases b : live t
    · have z : termValue t a=0 := by
        by_cases e : t.2=0
        · simp [termValue,e]
        · have h : blocked t.1=true := by cases v : blocked t.1 <;> simp_all [live]
          simp [termValue,blocked_value h a]
      simp [b,value,ih,z]
    · simp [b,value,ih]

def cleanTerm (t : Term) : Term := (clean t.1,t.2)

theorem clean_term_value (t : Term) (a : Assignment) : termValue (cleanTerm t) a=termValue t a := by
  simp [cleanTerm,termValue,clean_value]

theorem clean_sum_value (s : Sum) (a : Assignment) : value (s.map cleanTerm) a=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih => simp [value,clean_term_value,ih]

def compact (p : Int) (s : Sum) : Sum := (consolidate p (s.map cleanTerm)).filter live

theorem compact_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (compact p s) a) (value s a) := by
  rw [compact,filter_value,←clean_sum_value s a]
  exact consolidate_value p _ a

theorem add_key_length (p : Int) (t : Term) (s : Sum) : (addKey p t s).length≤s.length+1 := by
  induction s with
  | nil => simp [addKey]
  | cons u us ih => unfold addKey; split <;> simp only [List.length_cons] <;> omega

theorem consolidate_length (p : Int) (s : Sum) : (consolidate p s).length≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih => have h := add_key_length p t (consolidate p ts); simp only [consolidate,List.length_cons]; omega

theorem compact_length (p : Int) (s : Sum) : (compact p s).length≤s.length := by
  have h := Nat.le_trans (List.length_filter_le live (consolidate p (s.map cleanTerm)))
    (consolidate_length p (s.map cleanTerm))
  simpa [compact] using h

def mulTerm (p : Int) (t u : Term) : Term :=
  (clean (merge p t.1 u.1),(t.2*u.2)%p)

theorem mul_term_value (p : Int) (t u : Term) (a : Assignment) :
    Congruent p (termValue (mulTerm p t u) a) (termValue t a*termValue u a) := by
  simp only [termValue,mulTerm,clean_value]
  have h := congr_mul (Int.emod_emod (t.2*u.2) p) (merge_value p t.1 u.1 a)
  have e : t.2*u.2*(product t.1 a*product u.1 a)=(t.2*product t.1 a)*(u.2*product u.1 a) := by ac_rfl
  rw [e] at h
  exact h

theorem map_mul_value (p : Int) (t : Term) (s : Sum) (a : Assignment) :
    Congruent p (value (s.map (mulTerm p t)) a) (termValue t a*value s a) := by
  induction s with
  | nil => simp [value,Congruent]
  | cons u us ih =>
    simp only [List.map_cons,value,Int.mul_add]
    exact congr_add (mul_term_value p t u a) ih

def rawMul (p : Int) (s t : Sum) : Sum := s.flatMap fun e => t.map (mulTerm p e)

theorem raw_mul_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (rawMul p s t) a) (value s a*value t a) := by
  induction s with
  | nil => simp [rawMul,value,Congruent]
  | cons u us ih =>
    change Congruent p (value (t.map (mulTerm p u)++rawMul p us t) a) _
    rw [value_append,value,Int.add_mul]
    exact congr_add (map_mul_value p u t a) ih

def restrictTerm (p : Int) (x : Nat) (b : Bool) (t : Term) : Term :=
  (without x t.1,(t.2*atWeight p x b t.1)%p)

theorem restrict_term_value (p : Int) (x : Nat) (b : Bool) (t : Term) (a : Assignment) :
    Congruent p (termValue (restrictTerm p x b t) a) (termValue t (override a x b)) := by
  simp only [restrictTerm,termValue]
  have h := congr_mul (Int.emod_emod (t.2*atWeight p x b t.1) p)
    (show Congruent p (product (without x t.1) a) (product (without x t.1) a) from rfl)
  rw [Int.mul_assoc] at h
  exact h.trans (congr_mul (show Congruent p t.2 t.2 from rfl) (at_weight_factor p x b t.1 a))

theorem restrict_raw_value (p : Int) (x : Nat) (b : Bool) (s : Sum) (a : Assignment) :
    Congruent p (value (s.map (restrictTerm p x b)) a) (value s (override a x b)) := by
  induction s with
  | nil => rfl
  | cons t ts ih => exact congr_add (restrict_term_value p x b t a) ih

def sumUses (x : Nat) (s : Sum) : Bool := s.any (fun t => uses x t.1)

theorem sum_absent {x : Nat} {s : Sum} (h : sumUses x s=false) (a : Assignment) (b : Bool) :
    value s (override a x b)=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    have e : uses x t.1=false ∧ sumUses x ts=false := by simpa [sumUses] using h
    simp only [value,termValue,absent_product e.1,ih e.2]

end PvsNP.CNF.UnaryWeight
