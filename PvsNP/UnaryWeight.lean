import PvsNP.RankInvariants

/-! Sparse products of arbitrary unary weights over a residue ring.
Unlike Boolean cylinders, the weight of either branch may be any
residue. The index-sorted insertion combines repeated variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial (Congruent congr_mul congr_add)
open VariableElimination (override)

abbrev Assignment := Nat → Bool
structure Weight where
  index : Nat
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Weight.atBit (w : Weight) (b : Bool) : Int := if b then w.hi else w.lo
def Weight.value (w : Weight) (a : Assignment) : Int := w.atBit (a w.index)

abbrev Key := List Weight

def product : Key → Assignment → Int
  | [],_ => 1
  | w::ws,a => w.value a*product ws a

def reduced (p : Int) (w : Weight) : Weight := ⟨w.index,w.lo%p,w.hi%p⟩

theorem reduced_value (p : Int) (w : Weight) (a : Assignment) :
    Congruent p ((reduced p w).value a) (w.value a) := by
  unfold Weight.value Weight.atBit reduced
  cases a w.index <;> exact Int.emod_emod _ _

def mergeWeight (p : Int) (u v : Weight) : Weight :=
  ⟨u.index,(u.lo*v.lo)%p,(u.hi*v.hi)%p⟩

theorem merge_weight_value (p : Int) (u v : Weight) (h : u.index=v.index) (a : Assignment) :
    Congruent p ((mergeWeight p u v).value a) (u.value a*v.value a) := by
  unfold Weight.value Weight.atBit mergeWeight
  rw [←h]
  cases a u.index <;> exact Int.emod_emod _ _

def insert (p : Int) (w : Weight) : Key → Key
  | [] => [reduced p w]
  | u::us =>
    if w.index=u.index then mergeWeight p w u::us
    else if w.index<u.index then reduced p w::u::us
    else u::insert p w us

theorem insert_value (p : Int) (w : Weight) (s : Key) (a : Assignment) :
    Congruent p (product (insert p w s) a) (w.value a*product s a) := by
  induction s with
  | nil => simpa [insert,product] using reduced_value p w a
  | cons u us ih =>
    simp only [insert]
    split
    next eq =>
      change Congruent p ((mergeWeight p w u).value a*product us a)
        (w.value a*(u.value a*product us a))
      rw [←Int.mul_assoc]
      exact congr_mul (merge_weight_value p w u eq a)
        (show Congruent p (product us a) (product us a) from rfl)
    next ne =>
      split
      · change Congruent p ((reduced p w).value a*product (u::us) a)
          (w.value a*product (u::us) a)
        exact congr_mul (reduced_value p w a) (show Congruent p (product (u::us) a) (product (u::us) a) from rfl)
      · change Congruent p (u.value a*product (insert p w us) a)
          (w.value a*(u.value a*product us a))
        have h := congr_mul (show Congruent p (u.value a) (u.value a) from rfl) ih
        have e : u.value a*(w.value a*product us a)=w.value a*(u.value a*product us a) := by ac_rfl
        rwa [e] at h

def merge (p : Int) : Key → Key → Key
  | [],s => s
  | w::ws,s => insert p w (merge p ws s)

theorem merge_value (p : Int) (s t : Key) (a : Assignment) :
    Congruent p (product (merge p s t) a) (product s a*product t a) := by
  induction s with
  | nil => simp [merge,product,Congruent]
  | cons w ws ih =>
    have h := (insert_value p w (merge p ws t) a).trans
      (congr_mul (show Congruent p (w.value a) (w.value a) from rfl) ih)
    simpa only [merge,product,Int.mul_assoc,Congruent] using h

def neutral (w : Weight) : Bool := w.lo==1 && w.hi==1
def clean (s : Key) : Key := s.filter (fun w => !neutral w)

theorem neutral_value {w : Weight} (h : neutral w=true) (a : Assignment) :
    w.value a=1 := by
  have e : w.lo=1 ∧ w.hi=1 := by simpa [neutral] using h
  unfold Weight.value Weight.atBit
  cases a w.index <;> simp [e]

theorem clean_value (s : Key) (a : Assignment) : product (clean s) a=product s a := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    cases b : neutral w
    · simp [clean,b,product] at *
      rw [ih]
    · have e := neutral_value b a
      simp [clean,b,product,e] at *
      exact ih

def without (x : Nat) (s : Key) : Key := s.filter (fun w => w.index != x)

def atWeight (p : Int) (x : Nat) (b : Bool) : Key → Int
  | [] => 1%p
  | w::ws => if w.index=x then (w.atBit b*atWeight p x b ws)%p else atWeight p x b ws

theorem weight_override_same (a : Assignment) (w : Weight) (x : Nat) (b : Bool)
    (h : w.index=x) : w.value (override a x b)=w.atBit b := by simp [Weight.value,override,h]

theorem weight_override_other (a : Assignment) (w : Weight) (x : Nat) (b : Bool)
    (h : w.index≠x) : w.value (override a x b)=w.value a := by simp [Weight.value,override,h]

theorem at_weight_factor (p : Int) (x : Nat) (b : Bool) (s : Key) (a : Assignment) :
    Congruent p (atWeight p x b s*product (without x s) a) (product s (override a x b)) := by
  induction s with
  | nil => simp [atWeight,product,without,Congruent]
  | cons w ws ih =>
    by_cases e : w.index=x
    · have l : without x (w::ws)=without x ws := by simp [without,e]
      rw [l]
      simp only [atWeight,e,ite_true,product,weight_override_same a w x b e]
      have h := congr_mul (Int.emod_emod (w.atBit b*atWeight p x b ws) p)
        (show Congruent p (product (without x ws) a) (product (without x ws) a) from rfl)
      rw [Int.mul_assoc] at h
      exact h.trans (congr_mul (show Congruent p (w.atBit b) (w.atBit b) from rfl) ih)
    · have l : without x (w::ws)=w::without x ws := by simp [without,e]
      rw [l]
      simp only [atWeight,e,ite_false,product,weight_override_other a w x b e]
      have h := congr_mul (show Congruent p (w.value a) (w.value a) from rfl) ih
      simpa only [Int.mul_left_comm] using h

theorem override_self (a : Assignment) (x : Nat) : override a x (a x)=a := by
  funext i
  by_cases e : i=x <;> simp [override,e]

theorem at_weight_original (p : Int) (x : Nat) (s : Key) (a : Assignment) :
    Congruent p (atWeight p x (a x) s*product (without x s) a) (product s a) := by
  simpa only [override_self] using at_weight_factor p x (a x) s a

def uses (x : Nat) (s : Key) : Bool := s.any (fun w => w.index==x)

theorem absent_product {x : Nat} {s : Key} (h : uses x s=false) (a : Assignment) (b : Bool) :
    product s (override a x b)=product s a := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    have e : w.index≠x ∧ uses x ws=false := by simpa [uses] using h
    simp only [product,weight_override_other a w x b e.1,ih e.2]

def modProduct (p : Int) : Key → Assignment → Int
  | [],_ => 1%p
  | w::ws,a => (w.value a*modProduct p ws a)%p

theorem mod_product_exact (p : Int) (s : Key) (a : Assignment) :
    modProduct p s a=product s a%p := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    simp only [modProduct,product,ih]
    rw [Int.mul_emod (w.value a),Int.emod_emod,←Int.mul_emod]

end PvsNP.CNF.UnaryWeight
