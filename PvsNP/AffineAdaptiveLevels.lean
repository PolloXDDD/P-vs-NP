import PvsNP.AffineLevelCost

/-! Bonferroni bounds are not monotone even along a single parity.
Scan the shared table, testing every intermediate certified bound
and returning the first decisive order. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

theorem union_mass_append (es cs : Events) : mass (es++cs)=mass es+mass cs := by
  simp [mass,List.map_append,List.sum_append]

def addLevelMass (k pos neg row : Nat) : Nat × Nat :=
  if k%2=0 then (pos+row,neg) else (pos,neg+row)

theorem add_level_mass_exact (n k : Nat) (es : Events) :
    addLevelMass k (positiveMass n es k) (negativeMass n es k) (mass (level n es k))=
      (positiveMass n es (k+1),negativeMass n es (k+1)) := by
  unfold positiveMass negativeMass addLevelMass
  rw [signedLevels]
  split <;> simp_all [union_mass_append]

def massVerdict (k base pos neg : Nat) (exactLevel : Bool) : Option Bool :=
  if (k%2==1 || exactLevel) && pos<base+neg then some true
  else if (k%2==0 || exactLevel) && base+neg≤pos then some false
  else none

theorem mass_verdict_exact (n k : Nat) (p : Problem) :
    massVerdict k (2^p.1.key.free) (positiveMass n p.2 k) (negativeMass n p.2 k)
      (level n p.2 k).isEmpty=higherTest n k p := rfl

/-- The final table row is a lookahead for exactness, not another
tested partial sum. No Gaussian intersection is performed here. -/
def scanTable (base : Nat) (k pos neg : Nat) : List Events → Option (Nat × Bool)
  | row::next::rest =>
    let s := addLevelMass k pos neg (mass row)
    match massVerdict (k+1) base s.1 s.2 next.isEmpty with
    | some b => some (k+1,b)
    | none => scanTable base (k+1) s.1 s.2 (next::rest)
  | _ => none

theorem scan_sound (n : Nat) (p : Problem) (k d : Nat) {j : Nat} {b : Bool}
    (e : scanTable (2^p.1.key.free) k (positiveMass n p.2 k) (negativeMass n p.2 k)
      (levelList n p.2 k (d+1))=some (j,b)) :
    k<j ∧ j≤k+d ∧ higherTest n j p=some b := by
  induction d generalizing k with
  | zero => contradiction
  | succ d ih =>
    change (let s := addLevelMass k (positiveMass n p.2 k) (negativeMass n p.2 k) (mass (level n p.2 k))
      match massVerdict (k+1) (2^p.1.key.free) s.1 s.2 (level n p.2 (k+1)).isEmpty with
      | some b => some (k+1,b)
      | none => scanTable (2^p.1.key.free) (k+1) s.1 s.2 (levelList n p.2 (k+1) (d+1)))=
        some (j,b) at e
    rw [add_level_mass_exact] at e
    dsimp only at e
    rw [mass_verdict_exact] at e
    cases h : higherTest n (k+1) p with
    | some c =>
      simp only [h,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨by omega,by omega,h⟩
    | none =>
      rw [h] at e
      obtain ⟨a,z,q⟩ := ih (k+1) e
      exact ⟨by omega,by omega,q⟩

theorem scan_none (n : Nat) (p : Problem) (k d : Nat)
    (e : scanTable (2^p.1.key.free) k (positiveMass n p.2 k) (negativeMass n p.2 k)
      (levelList n p.2 k (d+1))=none) :
    ∀ j,k<j → j≤k+d → higherTest n j p=none := by
  induction d generalizing k with
  | zero => intro j h1 h2; omega
  | succ d ih =>
    change (let s := addLevelMass k (positiveMass n p.2 k) (negativeMass n p.2 k) (mass (level n p.2 k))
      match massVerdict (k+1) (2^p.1.key.free) s.1 s.2 (level n p.2 (k+1)).isEmpty with
      | some b => some (k+1,b)
      | none => scanTable (2^p.1.key.free) (k+1) s.1 s.2 (levelList n p.2 (k+1) (d+1)))=none at e
    rw [add_level_mass_exact] at e
    dsimp only at e
    rw [mass_verdict_exact] at e
    cases h : higherTest n (k+1) p with
    | some c => simp [h] at e
    | none =>
      rw [h] at e
      intro j lo hi
      by_cases eq : j=k+1
      · simpa [eq] using h
      · exact ih (k+1) e j (by omega) (by omega)

def scanHigher (n cap : Nat) (p : Problem) : Option (Nat × Bool) :=
  scanTable (2^p.1.key.free) 0 0 0 (levelTable n (cap+1) p.2)

theorem scan_higher_sound {n cap j : Nat} {p : Problem} {b : Bool}
    (e : scanHigher n cap p=some (j,b)) :
    0<j ∧ j≤cap ∧ higherTest n j p=some b := by
  unfold scanHigher at e
  rw [level_table_exact] at e
  have h := scan_sound n p 0 cap e
  simpa using h

theorem scan_higher_none {n cap : Nat} {p : Problem} (e : scanHigher n cap p=none) :
    ∀ j,0<j → j≤cap → higherTest n j p=none := by
  unfold scanHigher at e
  rw [level_table_exact] at e
  intro j h1 h2
  exact scan_none n p 0 cap e j h1 (by omega)

theorem scan_higher_complete {n cap : Nat} {p : Problem}
    (pos : 0<cap) (empty : level n p.2 cap=[]) :
    (scanHigher n cap p).isSome=true := by
  cases e : scanHigher n cap p with
  | some q => rfl
  | none =>
    have no := scan_higher_none e cap pos (Nat.le_refl _)
    have yes := higher_test_complete (n:=n) (p:=p) empty
    rw [no] at yes
    contradiction

def adaptiveDecision (n cap : Nat) (rs : System) (f : FormCNF) : Bool :=
  match prepare n rs f with
  | none => false
  | some p =>
    match scanHigher n cap p with
    | some (_,b) => b
    | none => overlapDecision n rs f

theorem adaptive_decision_exact {n cap : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    adaptiveDecision n cap rs f=true ↔ countForms n rs f>0 := by
  unfold adaptiveDecision
  cases e : prepare n rs f with
  | none => simp [count_no_base hr hf e]
  | some p =>
    change (match scanHigher n cap p with
      | some (_,b) => b
      | none => overlapDecision n rs f)=true ↔ _
    cases h : scanHigher n cap p with
    | none => exact overlap_decision_exact hr hf
    | some pair =>
      obtain ⟨j,b⟩ := pair
      have ht := (scan_higher_sound h).2.2
      have hh := prepare_info hr hf
      rw [←count_prepared hr hf e]
      exact higher_test_sound (hh.1 p e) (hh.2.1 p e).1 ht

/-- These concrete values prevent an incorrect monotonicity assumption
about the odd or even subsequences of the hierarchy. -/
theorem odd_bound_can_increase : alt 10 1 < alt 10 3 := by decide
theorem even_bound_can_decrease : alt 10 4 < alt 10 2 := by decide

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

theorem scan_first (n : Nat) (p : Problem) (k d : Nat) {j : Nat} {b : Bool}
    (e : scanTable (2^p.1.key.free) k (positiveMass n p.2 k) (negativeMass n p.2 k)
      (levelList n p.2 k (d+1))=some (j,b)) :
    ∀ i,k<i → i<j → higherTest n i p=none := by
  induction d generalizing k with
  | zero => contradiction
  | succ d ih =>
    change (let s := addLevelMass k (positiveMass n p.2 k) (negativeMass n p.2 k) (mass (level n p.2 k))
      match massVerdict (k+1) (2^p.1.key.free) s.1 s.2 (level n p.2 (k+1)).isEmpty with
      | some b => some (k+1,b)
      | none => scanTable (2^p.1.key.free) (k+1) s.1 s.2 (levelList n p.2 (k+1) (d+1)))=
        some (j,b) at e
    rw [add_level_mass_exact] at e
    dsimp only at e
    rw [mass_verdict_exact] at e
    cases h : higherTest n (k+1) p with
    | some c =>
      simp only [h,Option.some.injEq,Prod.mk.injEq] at e
      intro i h1 h2
      omega
    | none =>
      rw [h] at e
      intro i lo hi
      by_cases eq : i=k+1
      · simpa [eq] using h
      · exact ih (k+1) e i (by omega) hi

theorem scan_higher_first {n cap j : Nat} {p : Problem} {b : Bool}
    (e : scanHigher n cap p=some (j,b)) :
    ∀ i,0<i → i<j → higherTest n i p=none := by
  unfold scanHigher at e
  rw [level_table_exact] at e
  exact scan_first n p 0 cap e

theorem higher_true_certificate {n k : Nat} {p : Problem}
    (e : higherTest n k p=some true) :
    (k%2=1 ∨ level n p.2 k=[]) ∧ upperTest n k p=true := by
  unfold higherTest at e
  dsimp only at e
  split at e
  next yes =>
    obtain ⟨cond,h⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨?_,h⟩
    rcases Bool.or_eq_true_iff.mp cond with odd | exactLevel
    · exact .inl (beq_iff_eq.mp odd)
    · exact .inr (List.isEmpty_iff.mp exactLevel)
  next _ =>
    split at e <;> contradiction

def adaptiveWitness (n cap : Nat) (p : Problem) : Option Bits :=
  match scanHigher n cap p with
  | some (j,true) => fastHigherWitness n j p
  | _ => none

theorem adaptive_witness_sound {n cap : Nat} {p : Problem} (hp : p.Valid n)
    {a : Bits} (e : adaptiveWitness n cap p=some a) :
    a.length=n ∧ allowed p a=true := by
  unfold adaptiveWitness at e
  cases h : scanHigher n cap p with
  | none => simp [h] at e
  | some q =>
    obtain ⟨j,b⟩ := q
    cases b
    · simp [h] at e
    · rw [h] at e
      change fastHigherWitness n j p=some a at e
      rw [fast_higher_witness_exact] at e
      exact higher_witness_sound hp e

theorem adaptive_witness_complete {n cap j : Nat} {p : Problem} (hp : p.Valid n)
    (e : scanHigher n cap p=some (j,true)) :
    ∃ a,adaptiveWitness n cap p=some a := by
  obtain ⟨pos,_,h⟩ := scan_higher_sound e
  obtain ⟨cond,yes⟩ := higher_true_certificate h
  obtain ⟨a,ha⟩ := higher_witness_complete hp pos cond yes
  refine ⟨a,?_⟩
  unfold adaptiveWitness
  rw [e]
  change fastHigherWitness n j p=some a
  rw [fast_higher_witness_exact]
  exact ha

end PvsNP.CNF.Affine.Union
