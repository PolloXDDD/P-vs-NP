import PvsNP.Clauses
import PvsNP.StepCNF

/-!
Linear-size exactly-one selection with a fresh prefix bank.
The prefix records whether a selection has already occurred. Soundness
does not assume that the prefix bank was correctly constructed.
-/
set_option autoImplicit false
namespace PvsNP.LinearOneHot
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (Selected All Holds model_flatMap)

def cell {n : Nat} (id : Fin n → Nat) (prefixId : Fin (n+1) → Nat) (i : Fin n) : Formula :=
  Clauses.implies [⟨id i,true⟩] ⟨prefixId i.succ,true⟩ ++
  Clauses.implies [⟨prefixId i.castSucc,true⟩] ⟨prefixId i.succ,true⟩ ++
  Clauses.forbid [⟨prefixId i.castSucc,true⟩,⟨id i,true⟩]

def formula {n : Nat} (id : Fin n → Nat) (prefixId : Fin (n+1) → Nat) : Formula :=
  [(List.finRange n).map (fun i => ⟨id i,true⟩)] ++
  (List.finRange n).flatMap (cell id prefixId)

theorem cell_correct {n : Nat} (a : Assignment) (id : Fin n → Nat)
    (prefixId : Fin (n+1) → Nat) (i : Fin n) :
    Model a (cell id prefixId i) ↔
      (a (id i)=true → a (prefixId i.succ)=true) ∧
      (a (prefixId i.castSucc)=true → a (prefixId i.succ)=true) ∧
      ¬ (a (prefixId i.castSucc)=true ∧ a (id i)=true) := by
  simp [cell,model_append,Clauses.implies_correct,Clauses.forbid_correct,
    Clauses.All,Clauses.Holds]

theorem prefix_propagates {n : Nat} (a : Assignment) (id : Fin n → Nat)
    (prefixId : Fin (n+1) → Nat)
    (h : ∀ i : Fin n, Model a (cell id prefixId i))
    (k l : Nat) (kl : k≤l) (ln : l≤n)
    (hk : a (prefixId ⟨k,by omega⟩)=true) :
    a (prefixId ⟨l,by omega⟩)=true := by
  induction l with
  | zero =>
    have e : k=0 := by omega
    subst k
    exact hk
  | succ l ih =>
    by_cases eq : k=l+1
    · subst k; exact hk
    · have lt : l<n := by omega
      have hpre := ih (by omega) (by omega) hk
      exact (cell_correct a id prefixId ⟨l,lt⟩).mp (h ⟨l,lt⟩) |>.2.1 hpre

theorem unique_true {n : Nat} {a : Assignment} {id : Fin n → Nat}
    {prefixId : Fin (n+1) → Nat}
    (h : ∀ i : Fin n, Model a (cell id prefixId i)) {i j : Fin n}
    (hi : a (id i)=true) (hj : a (id j)=true) : i=j := by
  have bad (u v : Fin n) (hu : a (id u)=true) (hv : a (id v)=true) (lt : u.val<v.val) : False := by
    have p := (cell_correct a id prefixId u).mp (h u) |>.1 hu
    have pv := prefix_propagates a id prefixId h (u.val+1) v.val (by omega) (by omega) p
    exact (cell_correct a id prefixId v).mp (h v) |>.2.2 ⟨pv,hv⟩
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact (bad i j hi hj lt).elim
  · exact Fin.ext eq
  · exact (bad j i hj hi gt).elim

theorem formula_sound {n : Nat} {a : Assignment} {id : Fin n → Nat}
    {prefixId : Fin (n+1) → Nat}
    (h : Model a (formula id prefixId)) : ∃ i, Selected a id i := by
  rw [formula,model_append,Clauses.model_single,model_flatMap] at h
  obtain ⟨⟨l,hl,yes⟩,hc⟩ := h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  refine ⟨i,?_⟩
  intro j
  by_cases eq : j=i
  · subst j; simpa [Holds] using yes
  · have hf : a (id j)=false := by
      cases he : a (id j) with
      | false => rfl
      | true => exact (eq (unique_true (fun k => hc k (by simp)) he yes)).elim
    simp [eq,hf]

def PrefixMatches {n : Nat} (a : Assignment) (prefixId : Fin (n+1) → Nat) (i : Fin n) : Prop :=
  ∀ k, a (prefixId k)=decide (i.val<k.val)

theorem formula_complete {n : Nat} {a : Assignment} {id : Fin n → Nat}
    {prefixId : Fin (n+1) → Nat} {i : Fin n}
    (hi : Selected a id i) (hp : PrefixMatches a prefixId i) :
    Model a (formula id prefixId) := by
  rw [formula,model_append,Clauses.model_single,model_flatMap]
  refine ⟨⟨⟨id i,true⟩,List.mem_map.mpr ⟨i,by simp,rfl⟩,(Clauses.selected_true hi).mpr rfl⟩,?_⟩
  intro j _
  rw [cell_correct]
  simp only [hi j,hp j.succ,hp j.castSucc,decide_eq_true_eq,Fin.val_succ,Fin.val_castSucc]
  constructor
  · intro e
    subst j; omega
  · constructor
    · omega
    · intro ⟨lt,eq⟩
      subst j; omega

theorem clauses_count {n : Nat} (id : Fin n → Nat) (prefixId : Fin (n+1) → Nat) :
    (formula id prefixId).length=1+3*n := by
  unfold formula
  rw [List.length_append,StepCNF.flatMap_length_const _ _ 3 (by intro i _; rfl)]
  simp [Nat.mul_comm]

def prefixId (base : Nat) {n : Nat} (k : Fin (n+1)) : Nat := base+k.val

def encode {n : Nat} (base : Nat) (i : Fin n) (a : Assignment) : Assignment :=
  fun v => if base≤v ∧ v<base+n+1 then decide (i.val<v-base) else a v

theorem encode_matches {n : Nat} (base : Nat) (i : Fin n) (a : Assignment) :
    PrefixMatches (encode base i a) (prefixId base) i := by
  intro k
  have h : base≤prefixId base k ∧ prefixId base k<base+n+1 := by
    unfold prefixId
    omega
  unfold encode
  rw [ite_eq_left h]
  simp [prefixId]

theorem encode_outside {n : Nat} (base : Nat) (i : Fin n) (a : Assignment) (v : Nat)
    (h : v<base ∨ base+n+1≤v) : encode base i a v=a v := by
  unfold encode
  apply ite_eq_right
  omega

/-- The representation is interchangeable with the original one-hot
    constraint by extending into a fresh interval. -/
theorem extend {n : Nat} (id : Fin n → Nat) (base : Nat) (a : Assignment)
    (fresh : ∀ j, id j<base ∨ base+n+1≤id j)
    (h : Model a (Clauses.oneHot id)) :
    ∃ b : Assignment, (∀ v, v<base ∨ base+n+1≤v → b v=a v) ∧
      Model b (formula id (prefixId base)) := by
  obtain ⟨i,hi⟩ := (Clauses.oneHot_correct _ _).mp h
  let b := encode base i a
  have hs : Selected b id i := by
    intro j
    exact (encode_outside base i a (id j) (fresh j)).trans (hi j)
  exact ⟨b,encode_outside base i a,formula_complete hs (encode_matches base i a)⟩

theorem original_of_model {n : Nat} {id : Fin n → Nat} {prefixId : Fin (n+1) → Nat} {a : Assignment}
    (h : Model a (formula id prefixId)) : Model a (Clauses.oneHot id) :=
  (Clauses.oneHot_correct _ _).mpr (formula_sound h)

/-- In a model of the linear formula the prefix bank is in fact unique:
    before the chosen element it must be false (otherwise propagation
    violates the exclusion clause at that element), and afterwards true. -/
theorem prefix_forced {n : Nat} {a : Assignment} {id : Fin n → Nat}
    {prefixId : Fin (n+1) → Nat} {i : Fin n}
    (hi : Selected a id i) (h : Model a (formula id prefixId)) :
    PrefixMatches a prefixId i := by
  have hc : ∀ j : Fin n, Model a (cell id prefixId j) := by
    intro j
    exact (Clauses.model_flatMap _ _ _).mp ((model_append _ _ _).mp h).2 j (by simp)
  intro k
  by_cases lt : i.val<k.val
  · have p := (cell_correct a id prefixId i).mp (hc i) |>.1 ((Clauses.selected_true hi).mpr rfl)
    have hk := prefix_propagates a id prefixId hc (i.val+1) k.val (by omega) (by omega) p
    simpa [lt] using hk
  · have hk : a (prefixId k)=false := by
      cases he : a (prefixId k) with
      | false => rfl
      | true =>
        have p := prefix_propagates a id prefixId hc k.val i.val (by omega) (by omega) he
        exact ((cell_correct a id prefixId i).mp (hc i) |>.2.2
          ⟨p,(Clauses.selected_true hi).mpr rfl⟩).elim
    simp [lt,hk]

end PvsNP.LinearOneHot
