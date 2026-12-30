import PvsNP.BooleanModular

/-! A residue-only implementation of weighted inclusion-exclusion.
Reducing at every product and every signed join prevents the integer
values from growing with the number of event branches. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable
open DecisionDiagram.Branching.CoverTable.Signed (signed indicator)

def residueProduct (m : Int) : List Int → Int
  | [] => 1%m
  | a::as => ((a%m)*residueProduct m as)%m

theorem residueProduct_exact (m : Int) (as : List Int) :
    residueProduct m as=as.prod%m := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [residueProduct,List.prod_cons,ih]
    rw [←Int.mul_emod]

def residueSigned (m : Int) : Nat → (Bits → Int) → Int
  | 0,f => f []%m
  | k+1,f => (residueSigned m k (fun w => f (false::w))-
      residueSigned m k (fun w => f (true::w)))%m

theorem residueSigned_exact (m : Int) (k : Nat) (f : Bits → Int) :
    residueSigned m k f=signed k f%m := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [residueSigned,ih,signed]
    rw [←Int.sub_emod]

theorem residueSigned_congr (m : Int) (k : Nat) {f g : Bits → Int}
    (h : ∀ w,w.length=k → f w%m=g w%m) :
    residueSigned m k f=residueSigned m k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    simp only [residueSigned]
    rw [ih (fun w len => h (false::w) (by simp [len])),
      ih (fun w len => h (true::w) (by simp [len]))]

def residueWeighted (m : Int) (k : Nat) (rs : List Row) (xs : List Int) : Int :=
  residueSigned m k (fun s =>
    residueProduct m (List.zipWith (fun r x => weightedChoices r x s) rs xs))

theorem residueWeighted_exact (m : Int) (k : Nat) (rs : List Row) (xs : List Int) :
    residueWeighted m k rs xs=weightedSigned k rs xs%m := by
  unfold residueWeighted weightedSigned
  rw [←residueSigned_exact]
  apply residueSigned_congr
  intro w _
  rw [residueProduct_exact,Int.emod_emod]
  rfl

def modularExtension (n : Nat) (f : Formula) : Int :=
  residueWeighted (countModulus n) f.length (compile f (List.range n))
    (List.replicate n (countPoint n))

def recoverCount (n : Nat) (f : Formula) : Int :=
  (countScale n*modularExtension n f)%countModulus n

theorem recoverCount_exact {n : Nat} {f : Formula} (h : Bounded n f) :
    recoverCount n f=cubeCount n f := by
  unfold recoverCount modularExtension
  rw [residueWeighted_exact]
  rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod,recover_weighted n f h]

/-- Even without recovering the count, a zero residue detects UNSAT
exactly at this modulus and point. No primality premise is needed. -/
theorem modularExtension_zero {n : Nat} {f : Formula} (h : Bounded n f) :
    modularExtension n f=0 ↔ ¬ Satisfiable f := by
  constructor
  · intro z sat
    have c := recoverCount_exact h
    unfold recoverCount at c
    rw [z,Int.mul_zero,Int.zero_emod] at c
    have p := (cubeCount_sat h).mpr sat
    omega
  · intro no
    unfold modularExtension
    rw [residueWeighted_exact]
    have z := weighted_unsat_zero no (List.replicate n (countPoint n)) (by simpa using h)
    simp only [List.length_replicate] at z
    rw [z,Int.zero_emod]

def modularSAT (f : Formula) : Bool :=
  modularExtension (formulaCode f).length f != 0

theorem modularSAT_correct (f : Formula) : modularSAT f=true ↔ Satisfiable f := by
  have h : Bounded (formulaCode f).length f := fun _ hc _ hl => lit_lt_formula hc hl
  simp only [modularSAT, bne_iff_ne]
  exact (not_congr (modularExtension_zero h)).trans Classical.not_not

theorem residueProduct_range {m : Int} (h : 0<m) (as : List Int) :
    0≤residueProduct m as ∧ residueProduct m as<m := by
  rw [residueProduct_exact]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ h⟩

theorem residueSigned_range {m : Int} (h : 0<m) (k : Nat) (f : Bits → Int) :
    0≤residueSigned m k f ∧ residueSigned m k f<m := by
  rw [residueSigned_exact]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ h⟩

theorem modulus_binary_bound (n : Nat) : countModulus n<(2:Int)^(n+2) := by
  have h := scale_pos n
  unfold countScale at h
  simp only [countModulus,countScale,Int.pow_succ]
  omega

theorem modularExtension_range (n : Nat) (f : Formula) :
    0≤modularExtension n f ∧ modularExtension n f<(2:Int)^(n+2) := by
  have h := residueSigned_range (modulus_pos n) f.length
    (fun s => residueProduct (countModulus n)
      (List.zipWith (fun r x => weightedChoices r x s)
        (compile f (List.range n)) (List.replicate n (countPoint n))))
  exact ⟨h.1,Int.lt_trans h.2 (modulus_binary_bound n)⟩

theorem product_input_bound {m a b : Int} (h : 0<m)
    (ha : 0≤a ∧ a<m) (hb : 0≤b ∧ b<m) :
    0≤a*b ∧ a*b<m*m := by
  exact ⟨Int.mul_nonneg ha.1 hb.1,
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ha.2) hb.1)
      (Int.mul_lt_mul_of_pos_left hb.2 h)⟩

theorem signed_input_bound {m a b : Int}
    (ha : 0≤a ∧ a<m) (hb : 0≤b ∧ b<m) :
    -m<a-b ∧ a-b<m := by omega

end PvsNP.CNF.BooleanPolynomial
