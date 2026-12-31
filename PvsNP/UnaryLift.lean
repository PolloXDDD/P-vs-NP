import PvsNP.UnaryPool

/-! Transport the verified cylinder compiler to weighted products.
This retains the conditioned-clause shortcut and does not enumerate
assignments of the clause boundary. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial (Congruent congr_add congr_mul)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

def posWeight (i : Nat) : Weight := ⟨i,0,1⟩
def negWeight (i : Nat) : Weight := ⟨i,1,0⟩

theorem pos_value (i : Nat) (a : Assignment) : (posWeight i).value a=indicator (a i) := by
  unfold posWeight Weight.value Weight.atBit indicator
  cases a i <;> rfl

theorem neg_value (i : Nat) (a : Assignment) : (negWeight i).value a=indicator (!a i) := by
  unfold negWeight Weight.value Weight.atBit indicator
  cases a i <;> rfl

theorem product_append (s t : Key) (a : Assignment) :
    product (s++t) a=product s a*product t a := by
  induction s with
  | nil => simp [product]
  | cons w ws ih => simp [product,ih,Int.mul_assoc]

theorem pos_product (xs : List Nat) (a : Assignment) :
    product (xs.map posWeight) a=indicator (xs.all a) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,product,pos_value,ih,List.all_cons,indicator_and]

theorem neg_product (xs : List Nat) (a : Assignment) :
    product (xs.map negWeight) a=indicator (xs.all fun i => !a i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,product,neg_value,ih,List.all_cons,indicator_and]

def liftKey (c : RankCube.Cube) : Key := c.pos.map posWeight++c.neg.map negWeight

theorem lift_key_exact (c : RankCube.Cube) (a : Assignment) :
    product (liftKey c) a=RankCube.eval c a := by
  simp [liftKey,product_append,pos_product,neg_product,RankCube.eval,RankCube.accepts,indicator_and]

def liftTerm (p : Int) (t : RankCube.Term) : Term := (clean (merge p (liftKey t.1) []),t.2%p)

theorem lift_term_exact (p : Int) (t : RankCube.Term) (a : Assignment) :
    Congruent p (termValue (liftTerm p t) a) (t.2*RankCube.eval t.1 a) := by
  simp only [liftTerm,termValue,clean_value]
  have h := merge_value p (liftKey t.1) [] a
  rw [lift_key_exact,show product [] a=1 from rfl,Int.mul_one] at h
  exact congr_mul (Int.emod_emod _ _) h

theorem lift_raw_exact (p : Int) (s : RankCube.Sum) (a : Assignment) :
    Congruent p (value (s.map (liftTerm p)) a) (RankCube.value s a) := by
  induction s with
  | nil => rfl
  | cons t ts ih => exact congr_add (lift_term_exact p t a) ih

def lift (p : Int) (s : RankCube.Sum) : Sum := compress p (s.map (liftTerm p))

theorem lift_exact (p : Int) (s : RankCube.Sum) (a : Assignment) :
    Congruent p (value (lift p s) a) (RankCube.value s a) :=
  (compress_value p _ a).trans (lift_raw_exact p s a)

def one (p : Int) : Sum := compress p [([],1)]

theorem one_value (p : Int) (a : Assignment) : Congruent p (value (one p) a) 1 := by
  have h := compress_value p [([],1)] a
  simpa [one,value,termValue,product] using h

def encodeClause (p : Int) (c : Clause) : Sum := lift p (RankCube.encodeClause p c)

theorem encode_exact (p : Int) (c : Clause) (a : Assignment) :
    Congruent p (value (encodeClause p c) a) (indicator (InterfaceTable.clauseTest c a)) :=
  (lift_exact p _ a).trans (RankCube.encode_exact p c a)

def conditionClause (p : Int) (x : Nat) (b : Bool) (c : Clause) : Sum :=
  lift p (RankCube.conditionClause p x b c)

theorem condition_clause_exact (p : Int) (x : Nat) (b : Bool) (c : Clause) (a : Assignment) :
    Congruent p (value (conditionClause p x b c) a)
      (indicator (InterfaceTable.clauseTest c (VariableElimination.override a x b))) :=
  (lift_exact p _ a).trans (RankCube.condition_clause_exact p x b c a)

end PvsNP.CNF.UnaryWeight
