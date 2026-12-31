import PvsNP.RankCube

/-! Modular sums of rank-one cylinders, normalized by exact key
consolidation. No boundary truth table is constructed. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube
open VariableElimination (override)
open BooleanPolynomial (Congruent congr_add congr_mul)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

abbrev Term := Cube × Int
abbrev Sum := List Term

def value (s : Sum) (a : Assignment) : Int :=
  match s with
  | [] => 0
  | t::ts => t.2*eval t.1 a+value ts a

theorem value_append (s t : Sum) (a : Assignment) :
    value (s++t) a=value s a+value t a := by
  induction s with
  | nil => simp [value]
  | cons e es ih => simp only [List.cons_append,value,ih]; omega

def insert (p : Int) (t : Term) : Sum → Sum
  | [] => [(t.1,t.2%p)]
  | u::us => if u.1=t.1 then (u.1,(u.2+t.2)%p)::us else u::insert p t us

def consolidate (p : Int) : Sum → Sum
  | [] => []
  | t::ts => insert p t (consolidate p ts)

theorem insert_value (p : Int) (t : Term) (s : Sum) (a : Assignment) :
    Congruent p (value (insert p t s) a) (t.2*eval t.1 a+value s a) := by
  induction s with
  | nil =>
    simp only [insert,value,Int.add_zero]
    exact congr_mul (Int.emod_emod _ _) (show Congruent p (eval t.1 a) (eval t.1 a) from rfl)
  | cons u us ih =>
    unfold insert
    split
    next eq =>
      simp only [value]
      have c : Congruent p ((u.2+t.2)%p*eval u.1 a) ((u.2+t.2)*eval u.1 a) :=
        congr_mul (Int.emod_emod _ _) (show Congruent p (eval u.1 a) (eval u.1 a) from rfl)
      have d := congr_add c (show Congruent p (value us a) (value us a) from rfl)
      rw [Int.add_mul,eq] at d
      have e : u.2*eval t.1 a+t.2*eval t.1 a+value us a=
          t.2*eval t.1 a+(u.2*eval t.1 a+value us a) := by omega
      rw [e] at d
      simpa only [eq] using d
    next ne =>
      simp only [value]
      have c := congr_add (show Congruent p (u.2*eval u.1 a) (u.2*eval u.1 a) from rfl) ih
      have e : u.2*eval u.1 a+(t.2*eval t.1 a+value us a)=t.2*eval t.1 a+(u.2*eval u.1 a+value us a) := by omega
      rw [e] at c
      exact c

theorem consolidate_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (consolidate p s) a) (value s a) := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    exact (insert_value p t (consolidate p ts) a).trans
      (congr_add (show Congruent p (t.2*eval t.1 a) (t.2*eval t.1 a) from rfl) ih)

def live (t : Term) : Bool := t.2!=0 && consistent t.1
def compact (p : Int) (s : Sum) : Sum := (consolidate p s).filter live

theorem filter_live_value (s : Sum) (a : Assignment) :
    value (s.filter live) a=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    cases b : live t
    · have z : t.2*eval t.1 a=0 := by
        by_cases e : t.2=0
        · simp [e]
        · have h : consistent t.1=false := by
            cases v : consistent t.1 <;> simp_all [live]
          simp [inconsistent_eval h a]
      simp [b,value,ih,z]
    · simp [b,value,ih]

theorem compact_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (compact p s) a) (value s a) := by
  rw [compact,filter_live_value]
  exact consolidate_value p s a

def add (p : Int) (s t : Sum) : Sum := compact p (s++t)

theorem add_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (add p s t) a) (value s a+value t a) := by
  rw [←value_append]
  exact compact_value p _ a

def mulTerm (p : Int) (t u : Term) : Term := (meet t.1 u.1,(t.2*u.2)%p)

theorem mul_term_value (p : Int) (t u : Term) (a : Assignment) :
    Congruent p ((mulTerm p t u).2*eval (mulTerm p t u).1 a)
      ((t.2*eval t.1 a)*(u.2*eval u.1 a)) := by
  unfold mulTerm
  rw [meet_eval]
  have h := congr_mul (Int.emod_emod (t.2*u.2) p)
    (show Congruent p (eval t.1 a*eval u.1 a) (eval t.1 a*eval u.1 a) from rfl)
  have e : t.2*u.2*(eval t.1 a*eval u.1 a)=(t.2*eval t.1 a)*(u.2*eval u.1 a) := by ac_rfl
  simpa only [e] using h

theorem map_mul_value (p : Int) (t : Term) (s : Sum) (a : Assignment) :
    Congruent p (value (s.map (mulTerm p t)) a) (t.2*eval t.1 a*value s a) := by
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
  | cons e es ih =>
    change Congruent p (value (t.map (mulTerm p e)++rawMul p es t) a) _
    rw [value_append,value,Int.add_mul]
    exact congr_add (map_mul_value p e t a) ih

def mul (p : Int) (s t : Sum) : Sum := compact p (rawMul p s t)

theorem mul_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (mul p s t) a) (value s a*value t a) :=
  (compact_value p _ a).trans (raw_mul_value p s t a)

def one (p : Int) : Sum := compact p [(unit,1)]

theorem one_value (p : Int) (a : Assignment) : Congruent p (value (one p) a) 1 := by
  have h := compact_value p [(unit,1)] a
  simpa [one,value,eval,accepts,unit,indicator] using h

def encodeClause (p : Int) : Clause → Sum
  | [] => []
  | [l] => compact p [(literalCube l,1)]
  | l::u::cs => compact p [(unit,1),(falseCube (l::u::cs),-1)]

theorem encode_exact (p : Int) (c : Clause) (a : Assignment) :
    Congruent p (value (encodeClause p c) a) (indicator (InterfaceTable.clauseTest c a)) := by
  cases c with
  | nil => rfl
  | cons l cs =>
    cases cs with
    | nil =>
      have h := compact_value p [(literalCube l,1)] a
      simpa [encodeClause,value,literal_eval,InterfaceTable.clauseTest] using h
    | cons u cs =>
      rw [clause_eval]
      have h := compact_value p [(unit,1),(falseCube (l::u::cs),-1)] a
      simp only [value,Int.one_mul,Int.neg_mul,Int.add_zero] at h
      have e : eval unit a=1 := by rfl
      rw [e] at h
      exact h

def restrictRaw (x : Nat) (b : Bool) : Sum → Sum
  | [] => []
  | t::ts => if compatible x b t.1 then (forget x t.1,t.2)::restrictRaw x b ts else restrictRaw x b ts

theorem restrict_raw_value (x : Nat) (b : Bool) (s : Sum) (a : Assignment) :
    value (restrictRaw x b s) a=value s (override a x b) := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    rw [value,restrict_eval]
    unfold restrictRaw
    split <;> simp_all [value]

def restrict (p : Int) (x : Nat) (b : Bool) (s : Sum) : Sum := compact p (restrictRaw x b s)

theorem restrict_value (p : Int) (x : Nat) (b : Bool) (s : Sum) (a : Assignment) :
    Congruent p (value (restrict p x b s) a) (value s (override a x b)) := by
  rw [←restrict_raw_value]
  exact compact_value p _ a

def sumUses (x : Nat) (s : Sum) : Bool := s.any fun t => uses x t.1

theorem absent_sum {x : Nat} {s : Sum} (h : sumUses x s=false) (a : Assignment) (b : Bool) :
    value s (override a x b)=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    have e : uses x t.1=false ∧ sumUses x ts=false := by
      simpa [sumUses] using h
    simp only [value,absent_eval e.1,ih e.2]

end PvsNP.CNF.RankCube
