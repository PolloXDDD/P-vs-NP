import PvsNP.CircuitCNF

/-!
Reusable Boolean constraints for finite-domain tableau encodings.
Each constraint is an actual list of CNF clauses with a semantic theorem.
-/
set_option autoImplicit false
namespace PvsNP.Clauses
open CNF
open CircuitCNF (Assignment Model model_append)

def Holds (a : Assignment) (l : Literal) : Prop := a l.index = l.positive

def All (a : Assignment) (ls : List Literal) : Prop := ∀ l ∈ ls, Holds a l

def neg (l : Literal) : Literal := ⟨l.index,!l.positive⟩

theorem holds_neg (a : Assignment) (l : Literal) :
    Holds a (neg l) ↔ ¬ Holds a l := by
  cases h : a l.index <;> cases hp : l.positive <;> simp [Holds,neg,h,hp]

theorem model_flatMap {α : Type} (a : Assignment) (xs : List α) (f : α → Formula) :
    Model a (xs.flatMap f) ↔ ∀ x ∈ xs, Model a (f x) := by
  constructor
  · intro h x hx c hc
    exact h c (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  · intro h c hc
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hc
    exact h x hx c hy

theorem model_single (a : Assignment) (c : Clause) :
    Model a [c] ↔ ∃ l ∈ c, Holds a l := by simp [Model,Holds]

/-- One clause enforces that a conjunction of literals cannot all hold. -/
def forbid (guard : List Literal) : Formula := [guard.map neg]

theorem forbid_correct (a : Assignment) (guard : List Literal) :
    Model a (forbid guard) ↔ ¬ All a guard := by
  classical
  rw [forbid,model_single]
  constructor
  · rintro ⟨l,hl,h⟩ all
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
    exact (holds_neg a g).mp h (all g hg)
  · intro h
    have ex : ∃ g ∈ guard, ¬ Holds a g := by
      apply Classical.byContradiction
      intro no
      exact h (fun g hg => Classical.byContradiction (fun nh => no ⟨g,hg,nh⟩))
    obtain ⟨g,hg,ng⟩ := ex
    exact ⟨neg g,List.mem_map.mpr ⟨g,hg,rfl⟩,(holds_neg a g).mpr ng⟩

/-- Implication from a conjunction to a single literal. -/
def implies (guard : List Literal) (out : Literal) : Formula :=
  [guard.map neg ++ [out]]

theorem implies_correct (a : Assignment) (guard : List Literal) (out : Literal) :
    Model a (implies guard out) ↔ (All a guard → Holds a out) := by
  classical
  rw [implies,model_single]
  constructor
  · rintro ⟨l,hl,yes⟩ all
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact ((holds_neg a g).mp yes (all g hg)).elim
    · have eq : l = out := by simpa using h
      exact eq ▸ yes
  · intro h
    by_cases all : All a guard
    · exact ⟨out,by simp,h all⟩
    · obtain ⟨l,hl,yes⟩ := (model_single a _).mp ((forbid_correct a guard).mpr all)
      exact ⟨l,List.mem_append_left _ hl,yes⟩

def impliesAll (guard out : List Literal) : Formula := out.flatMap (implies guard)

theorem impliesAll_correct (a : Assignment) (guard out : List Literal) :
    Model a (impliesAll guard out) ↔ (All a guard → All a out) := by
  rw [impliesAll,model_flatMap]
  constructor
  · intro h hg l hl
    exact (implies_correct _ _ _).mp (h l hl) hg
  · intro h l hl
    exact (implies_correct _ _ _).mpr (fun hg => h hg l hl)

theorem all_append (a : Assignment) (u v : List Literal) :
    All a (u++v) ↔ All a u ∧ All a v := by
  constructor
  · intro h
    exact ⟨fun l hl => h l (List.mem_append_left _ hl),fun l hl => h l (List.mem_append_right _ hl)⟩
  · rintro ⟨hu,hv⟩ l hl
    rcases List.mem_append.mp hl with h | h
    · exact hu l h
    · exact hv l h

theorem all_single (a : Assignment) (l : Literal) : All a [l] ↔ Holds a l := by simp [All]

/-- A guarded equality of two Boolean variables, not merely one direction
    of copying. Used for every unmodified tape cell. -/
def copy (guard : List Literal) (old new : Nat) : Formula :=
  implies (guard++[⟨old,true⟩]) ⟨new,true⟩ ++
  implies (guard++[⟨old,false⟩]) ⟨new,false⟩

theorem copy_correct (a : Assignment) (guard : List Literal) (old new : Nat) :
    Model a (copy guard old new) ↔ (All a guard → a old = a new) := by
  rw [copy,model_append,implies_correct,implies_correct,all_append,all_append,all_single,all_single]
  simp only [Holds]
  constructor
  · rintro ⟨ht,hf⟩ hg
    cases h : a old with
    | false => exact (hf ⟨hg,h⟩).symm
    | true => exact (ht ⟨hg,h⟩).symm
  · intro h
    exact ⟨fun ⟨hg,ht⟩ => (h hg).symm.trans ht,fun ⟨hg,hf⟩ => (h hg).symm.trans hf⟩

/-- All ordered pairs are used to keep the exact count simple. The diagonal
    pairs are tautological clauses, and do not constrain the model. -/
def pair {n : Nat} (id : Fin n → Nat) (i j : Fin n) : Clause :=
  if i = j then [⟨id i,true⟩,⟨id i,false⟩]
  else [⟨id i,false⟩,⟨id j,false⟩]

def oneHot {n : Nat} (id : Fin n → Nat) : Formula :=
  [(List.finRange n).map (fun i => ⟨id i,true⟩)] ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (pair id i))

def Selected {n : Nat} (a : Assignment) (id : Fin n → Nat) (i : Fin n) : Prop :=
  ∀ j, a (id j) = decide (j=i)

theorem model_pairs {n : Nat} (a : Assignment) (id : Fin n → Nat) :
    Model a ((List.finRange n).flatMap (fun i => (List.finRange n).map (pair id i))) ↔
      ∀ i j, i ≠ j → a (id i) = false ∨ a (id j) = false := by
  constructor
  · intro h i j ne
    have hc : pair id i j ∈ (List.finRange n).flatMap (fun i => (List.finRange n).map (pair id i)) :=
      List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
    simpa [pair,ne] using h _ hc
  · intro h c hc
    obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
    by_cases eq : i = j
    · cases ha : a (id i) <;> simp [pair,eq] <;> simp [ha]
    · simpa [pair,eq] using h i j eq

theorem oneHot_correct {n : Nat} (a : Assignment) (id : Fin n → Nat) :
    Model a (oneHot id) ↔ ∃ i, Selected a id i := by
  rw [oneHot,model_append,model_single,model_pairs]
  constructor
  · rintro ⟨⟨l,hl,yes⟩,pairs⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    refine ⟨i,fun j => ?_⟩
    have ti : a (id i) = true := yes
    by_cases eq : j=i
    · subst j; simp [ti]
    · have h := pairs j i eq
      cases h with
      | inl hf => simp [eq,hf]
      | inr hf => simp [ti] at hf
  · rintro ⟨i,sel⟩
    refine ⟨⟨⟨id i,true⟩,List.mem_map.mpr ⟨i,by simp,rfl⟩,?_⟩,?_⟩
    · have h := sel i; simpa [Holds] using h
    · intro j k ne
      by_cases hj : j=i
      · right
        have hk : k ≠ i := fun h => ne (hj.trans h.symm)
        simpa [hk] using sel k
      · left; simpa [hj] using sel j

theorem selected_unique {n : Nat} {a : Assignment} {id : Fin n → Nat} {i j : Fin n}
    (hi : Selected a id i) (hj : Selected a id j) : i = j := by
  have h := (hi i).symm.trans (hj i)
  simpa using h.symm

theorem selected_true {n : Nat} {a : Assignment} {id : Fin n → Nat}
    {i j : Fin n} (h : Selected a id i) : a (id j) = true ↔ j=i := by
  rw [h j]
  simp

theorem oneHot_clauses {n : Nat} (id : Fin n → Nat) :
    (oneHot id).length = n*n+1 := by
  have count (ls : List (Fin n)) : (ls.flatMap (fun i => (List.finRange n).map (pair id i))).length = ls.length*n := by
    induction ls with
    | nil => simp
    | cons i ls ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp only [oneHot,List.length_append,List.length_cons,List.length_nil,count,List.length_finRange]
  omega

theorem pair_length {n : Nat} (id : Fin n → Nat) (i j : Fin n) :
    (pair id i j).length = 2 := by by_cases h : i=j <;> simp [pair,h]

theorem oneHot_literals {n : Nat} (id : Fin n → Nat) :
    literalCount (oneHot id) = n+2*n*n := by
  unfold oneHot literalCount
  simp only [List.flatten_append,List.length_append,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.length_map,List.length_finRange]
  have count (ls : List (Fin n)) :
      ((ls.flatMap (fun i => (List.finRange n).map (pair id i))).flatten).length =
      2*n*ls.length := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.flatten_append,List.length_append,ih,List.length_cons]
      have h (ks : List (Fin n)) : ((ks.map (pair id i)).flatten).length = 2*ks.length := by
        induction ks with
        | nil => rfl
        | cons j ks ih =>
          simp only [List.map_cons,List.flatten_cons,List.length_append,pair_length,ih,List.length_cons]
          omega
      rw [h,List.length_finRange,Nat.mul_succ]
      omega
  rw [count,List.length_finRange]

/-- Guard an entire CNF by a conjunction of literals. This preserves the
    number of clauses and adds exactly the guard length to each clause. -/
def guardFormula (guard : List Literal) (f : Formula) : Formula :=
  f.map (fun c => guard.map neg ++ c)

theorem guardFormula_correct (a : Assignment) (guard : List Literal) (f : Formula) :
    Model a (guardFormula guard f) ↔ (All a guard → Model a f) := by
  classical
  constructor
  · intro h hg c hc
    have he : guard.map neg ++ c ∈ guardFormula guard f := List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨l,hl,yes⟩ := h _ he
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨g,hmem,rfl⟩ := List.mem_map.mp hl
      exact ((holds_neg a g).mp yes (hg g hmem)).elim
    · exact ⟨l,hl,yes⟩
  · intro h c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    by_cases hg : All a guard
    · obtain ⟨l,hl,yes⟩ := h hg r hr
      exact ⟨l,List.mem_append_right _ hl,yes⟩
    · obtain ⟨l,hl,yes⟩ := (model_single a _).mp ((forbid_correct a guard).mpr hg)
      exact ⟨l,List.mem_append_left _ hl,yes⟩

@[simp] theorem guardFormula_clauses (guard : List Literal) (f : Formula) :
    (guardFormula guard f).length = f.length := by simp [guardFormula]

theorem guardFormula_literals (guard : List Literal) (f : Formula) :
    literalCount (guardFormula guard f) = guard.length*f.length+literalCount f := by
  induction f with
  | nil => simp [guardFormula,literalCount]
  | cons c f ih =>
    unfold literalCount at *
    simp only [guardFormula,List.map_cons,List.flatten_cons,List.length_append,List.length_map,
      List.length_cons,Nat.mul_succ]
    change (List.map (fun c => List.map neg guard ++ c) f).flatten.length =
      guard.length*f.length+f.flatten.length at ih
    rw [ih]
    omega

end PvsNP.Clauses
