import PvsNP.BooleanCalculus

/-! Dynamic chaining for binary implications. If A => B and B => C,
the two derived products A(1-B)(1-C) and AB(1-C) sum to A(1-C).
This uses derived rows, not independent monomial multiples of inputs. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def opposite (l : Literal) : Literal := ⟨l.index,!l.positive⟩

def implication (a b : Literal) : Clause := [opposite a,b]

def chainHalf (k offset : Nat) (sign : Bool) : Formula :=
  implication ⟨0,sign⟩ ⟨offset+1,true⟩ ::
  ((List.range (k-1)).map fun i =>
    implication ⟨offset+i+1,true⟩ ⟨offset+i+2,true⟩) ++
  [implication ⟨offset+k,true⟩ ⟨0,!sign⟩]

def chain (k : Nat) : Formula := chainHalf k 0 true ++ chainHalf k k false

/-- Three new lines per resolution of two implications:
multiply previous consequence by (1-C), multiply input by A,
then add. The products have support on A,B,C. -/
def compose (i j fresh : Nat) (a c : Literal) : List Step :=
  [.multiply i c,.multiply j (opposite a),.add fresh (fresh+1)]

/-- Input rows are first; then each half repeatedly composes its
running result with the next original implication. -/
def halfSteps (k offset inputBase fresh : Nat) (sign : Bool) : List Step :=
  (List.range k).flatMap fun j =>
    let i := if j=0 then inputBase else fresh+3*(j-1)+2
    let c : Literal := if j+1=k then ⟨0,!sign⟩ else ⟨offset+j+2,true⟩
    compose i (inputBase+j+1) (fresh+3*j) ⟨0,sign⟩ c

def chainProof (k : Nat) : List Step :=
  let base := 2*(k+1)
  (List.range base).map Step.input ++
  halfSteps k 0 0 base true ++
  halfSteps k k (k+1) (base+3*k) false ++
  [.add (base+3*k-1) (base+6*k-1)]

theorem compose_length (i j fresh : Nat) (a c : Literal) :
    (compose i j fresh a c).length=3 := rfl

theorem half_length (k offset inputBase fresh : Nat) (sign : Bool) :
    (halfSteps k offset inputBase fresh sign).length=3*k := by
  unfold halfSteps
  have aux (xs : List Nat) :
      (xs.flatMap fun j =>
        compose (if j=0 then inputBase else fresh+3*(j-1)+2)
          (inputBase+j+1) (fresh+3*j) ⟨0,sign⟩
          (if j+1=k then ⟨0,!sign⟩ else ⟨offset+j+2,true⟩)).length=3*xs.length := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,compose_length,ih,List.length_cons]
      omega
  rw [aux,List.length_range]

theorem proof_length (k : Nat) : (chainProof k).length=8*k+3 := by
  simp [chainProof,half_length]
  omega

theorem opposite_truth (a : Bits) (l : Literal) :
    litSat a (opposite l)= !(litSat a l) := by
  cases l with
  | mk i v =>
    cases v <;> cases e : a[i]?.getD false <;> simp [opposite,litSat,e]

theorem implication_false (a : Bits) (x y : Literal) :
    clauseSat a (implication x y)= (!(litSat a x) || litSat a y) := by
  simp [implication,clauseSat,opposite_truth]

theorem compose_value (a : Bits) (x y z : Literal)
    (hx : x.index<a.length) (hy : y.index<a.length) (hz : z.index<a.length) :
    eval a (reduce (mul (clauseFalse a.length (implication x y)) (literalFalse a.length z) ++
      mul (clauseFalse a.length (implication y z)) (literalFalse a.length (opposite x)))) % 2 =
    eval a (clauseFalse a.length (implication x z)) % 2 := by
  have bxy : ∀ l∈implication x y,l.index<a.length := by
    intro l hl
    simp [implication] at hl
    rcases hl with rfl|rfl <;> simp [opposite,hx,hy]
  have byz : ∀ l∈implication y z,l.index<a.length := by
    intro l hl
    simp [implication] at hl
    rcases hl with rfl|rfl <;> simp [opposite,hy,hz]
  have bxz : ∀ l∈implication x z,l.index<a.length := by
    intro l hl
    simp [implication] at hl
    rcases hl with rfl|rfl <;> simp [opposite,hx,hz]
  have e := odd_reduce a
    (mul (clauseFalse a.length (implication x y)) (literalFalse a.length z) ++
      mul (clauseFalse a.length (implication y z)) (literalFalse a.length (opposite x)))
  rw [eval_append,eval_mul (fits_clause_false _ _) (fits_literal _ _),
    eval_mul (fits_clause_false _ _) (fits_literal _ _),
    eval_clause_false a _ bxy,eval_clause_false a _ byz,
    eval_literal_false a z hz,eval_literal_false a (opposite x) (by simpa [opposite] using hx),
    implication_false,implication_false,opposite_truth] at e
  rw [eval_clause_false a _ bxz,implication_false]
  cases xx : litSat a x <;> cases yy : litSat a y <;> cases zz : litSat a z <;>
    simp [Degree.odd,indicator,xx,yy,zz] at e ⊢ <;> omega

end PvsNP.CNF.BooleanPolynomial.Calculus
