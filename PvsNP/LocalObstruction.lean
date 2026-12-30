import PvsNP.Residual

/-! A uniform obstruction to inferring global SAT from satisfiability
of bounded subfamilies of constraints. A path of Boolean equalities
closed by disequality is inconsistent; deleting any one edge repairs
it. The construction is already 2-CNF. -/
set_option autoImplicit false
namespace PvsNP.CNF.LocalObstruction
open Residual (satisfies)

def eqPair (i j : Nat) : Formula :=
  [[⟨i,false⟩,⟨j,true⟩],[⟨i,true⟩,⟨j,false⟩]]

def nePair (i j : Nat) : Formula :=
  [[⟨i,true⟩,⟨j,true⟩],[⟨i,false⟩,⟨j,false⟩]]

theorem eqPair_correct (a : Nat → Bool) (i j : Nat) :
    satisfies a (eqPair i j) ↔ a i=a j := by
  cases hi : a i <;> cases hj : a j <;> simp [satisfies,eqPair,hi,hj]

theorem nePair_correct (a : Nat → Bool) (i j : Nat) :
    satisfies a (nePair i j) ↔ a i≠a j := by
  cases hi : a i <;> cases hj : a j <;> simp [satisfies,nePair,hi,hj]

def edge (n : Nat) (e : Fin (n+1)) : Formula :=
  if e.val<n then eqPair e.val (e.val+1) else nePair 0 n

def relation (n : Nat) (a : Nat → Bool) (e : Fin (n+1)) : Prop :=
  if e.val<n then a e.val=a (e.val+1) else a 0≠a n

theorem edge_correct (n : Nat) (e : Fin (n+1)) (a : Nat → Bool) :
    satisfies a (edge n e) ↔ relation n a e := by
  unfold edge relation
  split <;> first | exact eqPair_correct _ _ _ | exact nePair_correct _ _ _

def subformula (n : Nat) (es : List (Fin (n+1))) : Formula :=
  es.flatMap (edge n)

theorem subformula_correct (n : Nat) (es : List (Fin (n+1))) (a : Nat → Bool) :
    satisfies a (subformula n es) ↔ ∀ e ∈ es, relation n a e := by
  constructor
  · intro h e he
    apply (edge_correct n e a).mp
    intro c hc
    exact h c (List.mem_flatMap.mpr ⟨e,he,hc⟩)
  · intro h c hc
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hc
    exact (edge_correct n e a).mpr (h e he) c hm

def full (n : Nat) : Formula := subformula n (List.finRange (n+1))

theorem chain_equal (a : Nat → Bool) (n : Nat)
    (h : ∀ i<n, a i=a (i+1)) : a 0=a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).trans (h n (by omega))

theorem full_unsat (n : Nat) : ¬ Satisfiable (full n) := by
  rintro ⟨a,ha⟩
  have all := (subformula_correct n (List.finRange (n+1)) a).mp ha
  have chain : ∀ i<n, a i=a (i+1) := by
    intro i hi
    let e : Fin (n+1) := ⟨i,by omega⟩
    have h := all e (List.mem_finRange e)
    simpa [relation,e,hi] using h
  let last : Fin (n+1) := ⟨n,by omega⟩
  have bad := all last (List.mem_finRange last)
  have ne : a 0≠a n := by simpa [relation,last] using bad
  exact ne (chain_equal a n chain)

/-- A cut assignment repairs every edge but the chosen one. If the
    missing edge is the closing disequality, the constant assignment
    repairs the remaining equalities instead. -/
def cut (n : Nat) (missing : Fin (n+1)) (i : Nat) : Bool :=
  if missing.val<n then decide (missing.val<i) else false

theorem cut_correct (n : Nat) (missing e : Fin (n+1)) (hne : e≠missing) :
    relation n (cut n missing) e := by
  have ne : e.val≠missing.val := fun h => hne (Fin.ext h)
  unfold relation cut
  by_cases hm : missing.val<n
  · by_cases he : e.val<n
    · simp only [hm,he,ite_true]
      by_cases h : missing.val<e.val
      · have h' : missing.val<e.val+1 := by omega
        simp [h,h']
      · have h' : ¬missing.val<e.val+1 := by omega
        simp [h,h']
    · have en : e.val=n := by omega
      simp [hm,he]
  · have mn : missing.val=n := by omega
    have he : e.val<n := by omega
    simp [hm,he]

theorem missing_edge_sat (n : Nat) (es : List (Fin (n+1)))
    (missing : Fin (n+1)) (h : missing∉es) :
    Satisfiable (subformula n es) := by
  refine ⟨cut n missing,(subformula_correct n es _).mpr ?_⟩
  intro e he
  exact cut_correct n missing e (fun eq => h (eq ▸ he))

theorem short_subfamily_sat (n : Nat) (es : List (Fin (n+1))) (h : es.length≤n) :
    Satisfiable (subformula n es) := by
  have missing : ∃ e : Fin (n+1), e∉es := by
    apply Classical.byContradiction
    intro no
    have sub : List.finRange (n+1) ⊆ es := by
      intro e _
      exact Classical.byContradiction fun bad => no ⟨e,bad⟩
    have le := (List.nodup_finRange (n+1)).length_le_of_subset sub
    simp at le
    omega
  obtain ⟨e,he⟩ := missing
  exact missing_edge_sat n es e he

/-- Arbitrarily high bounded subfamily consistency is insufficient
    for global satisfiability. The example uses only clauses of width 2. -/
theorem bounded_locality_fails (k : Nat) :
    ¬ Satisfiable (full k) ∧
      ∀ es : List (Fin (k+1)), es.length≤k → Satisfiable (subformula k es) :=
  ⟨full_unsat k,short_subfamily_sat k⟩

theorem edge_width (n : Nat) (e : Fin (n+1)) (c : Clause) (h : c∈edge n e) :
    c.length=2 := by
  unfold edge at h
  split at h
  · simp [eqPair] at h
    rcases h with rfl | rfl <;> rfl
  · simp [nePair] at h
    rcases h with rfl | rfl <;> rfl

theorem full_width (n : Nat) (c : Clause) (h : c∈full n) : c.length=2 := by
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp h
  exact edge_width n e c he


/-- Even arbitrary small sublists of individual clauses are satisfiable,
    not just subfamilies of complete two-clause edge constraints. -/
theorem short_clause_subformula_sat (n : Nat) (cs : Formula)
    (sub : cs ⊆ full n) (len : cs.length≤n) : Satisfiable cs := by
  classical
  have source (c : {c // c∈cs}) : ∃ e : Fin (n+1), c.val ∈ edge n e := by
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp (sub c.property)
    exact ⟨e,h⟩
  let es := cs.attach.map fun c => Classical.choose (source c)
  have elen : es.length≤n := by simpa [es] using len
  obtain ⟨a,ha⟩ := short_subfamily_sat n es elen
  refine ⟨a,?_⟩
  intro c hc
  let z : {c // c∈cs} := ⟨c,hc⟩
  have mem : Classical.choose (source z) ∈ es := by
    apply List.mem_map.mpr
    exact ⟨z,by simp,rfl⟩
  exact ha c (List.mem_flatMap.mpr ⟨_,mem,Classical.choose_spec (source z)⟩)

end PvsNP.CNF.LocalObstruction
