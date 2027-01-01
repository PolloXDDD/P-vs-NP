import PvsNP.ResolutionMonomialReplacement

/-! An explicit finite registry shares representatives of equal
normalized monomial supports. Selecting a representative is only
a syntactic operation; each selected equality is proved separately
on the original allocated gate clauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed Gate)

def selectMonomial (key : List Nat) : List MonomialPlan→Option MonomialPlan
  | [] => none
  | m::ms => if m.support=key then some m else selectMonomial key ms

theorem select_monomial_sound {key : List Nat} {ms : List MonomialPlan} {m : MonomialPlan}
    (h : selectMonomial key ms=some m) : m∈ms ∧ m.support=key := by
  induction ms with
  | nil => simp [selectMonomial] at h
  | cons x xs ih =>
    by_cases e : x.support=key
    · simp [selectMonomial,e] at h
      subst m
      exact ⟨by simp,e⟩
    · have h' : selectMonomial key xs=some m := by simpa [selectMonomial,e] using h
      obtain ⟨mem,eq⟩ := ih h'
      exact ⟨List.mem_cons_of_mem _ mem,eq⟩

theorem select_monomial_exists {ms : List MonomialPlan} {m : MonomialPlan}
    (h : m∈ms) : ∃ r,selectMonomial m.support ms=some r := by
  induction ms with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x.support=m.support
    · exact ⟨x,by simp [selectMonomial,e]⟩
    · have mem : m∈xs := by
        rcases List.mem_cons.mp h with eq|mem
        · subst x
          exact False.elim (e rfl)
        · exact mem
      obtain ⟨r,hr⟩ := ih mem
      exact ⟨r,by simp [selectMonomial,e,hr]⟩

def representative (ms : List MonomialPlan) (m : MonomialPlan) : MonomialPlan :=
  (selectMonomial m.support ms).getD m

theorem representative_sound {ms : List MonomialPlan} {m : MonomialPlan}
    (h : m∈ms) : representative ms m∈ms ∧ (representative ms m).support=m.support := by
  obtain ⟨r,hr⟩ := select_monomial_exists h
  simpa [representative,hr] using select_monomial_sound hr

theorem representative_same {ms : List MonomialPlan} {x y : MonomialPlan}
    (hx : x∈ms) (eq : x.support=y.support) :
    representative ms x=representative ms y := by
  obtain ⟨r,hr⟩ := select_monomial_exists hx
  have hr' : selectMonomial y.support ms=some r := eq ▸ hr
  simp [representative,hr,hr']

def representatives (ms xs : List MonomialPlan) : List MonomialPlan :=
  xs.map (representative ms)

theorem representatives_length (ms xs : List MonomialPlan) :
    (representatives ms xs).length=xs.length := by simp [representatives]

theorem representative_pairs {db : Formula} {L : Nat} {ms xs : List MonomialPlan}
    (valid : ∀ m∈ms,m.Valid db L) (inc : ∀ m∈xs,m∈ms) :
    MonomialPairs db L xs (representatives ms xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have hx := inc x (by simp)
    have hs := representative_sound hx
    exact ⟨⟨valid x hx,valid _ hs.1,hs.2.symm⟩,ih (fun m hm => inc m (by simp [hm]))⟩

theorem representative_outputs_fit {ms xs : List MonomialPlan} {u : Nat}
    (inc : ∀ m∈xs,m∈ms) (fit : ∀ m∈ms,m.output<u) :
    ∀ a∈monomialOutputs (representatives ms xs),a<u := by
  intro a ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  exact fit _ (representative_sound (inc x hx)).1

theorem monomial_valid_extend {db out : Formula} {L : Nat} {m : MonomialPlan}
    (h : m.Valid db L) (inc : ∀ c∈db,c∈out) : m.Valid out L :=
  ⟨h.1,h.2.1,h.2.2.1,fun c hc => inc c (h.2.2.2 c hc)⟩

def registryWord (ms xs : List MonomialPlan) : List Nat := monomialOutputs (representatives ms xs)

def wordGateBound (n : Nat) : Nat := (1+n)*(n^2+n+1)

theorem registry_word_length (ms xs : List MonomialPlan) : (registryWord ms xs).length=xs.length := by
  simp [registryWord,monomialOutputs,representatives]

/-- Compare two explicit monomial sums with no externally supplied
representative assignment. The registry selects a common wire for
each normalized support. The original monomial and XOR blocks must
already be covered. Only the new representative XOR normalization
blocks are allocated now, using earlier registry output wires.

The hypothesis concerns canonical representative words, not semantic
circuit equivalence. The returned proof covers equality of the two
original outputs in the database augmented with the fresh gates. -/
theorem allocate_registry_comparison {db : Formula} {L start u v : Nat}
    {ms xs ys : List MonomialPlan}
    (valid : ∀ m∈ms,m.Valid db L) (lx : ∀ m∈xs,m∈ms) (ly : ∀ m∈ys,m∈ms)
    (fit : ∀ m∈ms,m.output<start)
    (lb : BlockRows db true u (monomialOutputs xs))
    (rb : BlockRows db true v (monomialOutputs ys))
    (eq : normalizeFactors true (registryWord ms xs)=normalizeFactors true (registryWord ms ys)) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed start gs ∧
      gs.length≤wordGateBound xs.length+wordGateBound ys.length ∧
      EqProof (db++constraints start gs)
        (blockOutput u (monomialOutputs xs)) (blockOutput v (monomialOutputs ys))
        (polynomialCompareCost L xs.length ys.length) := by
  obtain ⟨ps,qs,lp,rp,wf,bound,mid⟩ :=
    allocated_compare_proof (p := true) (u := start)
      (representative_outputs_fit lx fit) (representative_outputs_fit ly fit) eq
  let xw := registryWord ms xs
  let yw := registryWord ms ys
  let left := planGates true start (xw::ps)
  let b := start+left.length
  let right := planGates true b (yw::qs)
  let gs := left++right
  let out := db++constraints start gs
  have old : ∀ c∈db,c∈out := fun c hc => List.mem_append_left _ hc
  have new : ∀ c∈constraints start gs,c∈out := fun c hc => List.mem_append_right _ hc
  have la : BlockRows out true start xw := by
    apply block_rows
    intro c hc
    apply new
    change c∈constraints start (left++right)
    rw [ExtendedResolution.constraints_append]
    apply List.mem_append_left
    change c∈constraints start (planGates true start (xw::ps))
    rw [plan_constraints_cons]
    exact List.mem_append_left _ hc
  have ra : BlockRows out true b yw := by
    apply block_rows
    intro c hc
    apply new
    change c∈constraints start (left++right)
    rw [ExtendedResolution.constraints_append]
    apply List.mem_append_right
    change c∈constraints b (planGates true b (yw::qs))
    rw [plan_constraints_cons]
    exact List.mem_append_left _ hc
  have valid' : ∀ m∈ms,m.Valid out L := fun m hm => monomial_valid_extend (valid m hm) old
  have lproof := monomial_replacement (representative_pairs valid' lx)
    (block_rows_extend lb old) la
  have rproof := monomial_replacement (representative_pairs valid' ly)
    (block_rows_extend rb old) ra
  have middle : EqProof out (blockOutput start xw) (blockOutput b yw)
      (compareCost xw.length yw.length) := eq_proof_embed mid new
  refine ⟨gs,wf,?_,?_⟩
  · change gs.length≤wordGateBound xs.length+wordGateBound ys.length
    change gs.length≤wordGateBound xw.length+wordGateBound yw.length at bound
    simpa only [xw,yw,registry_word_length] using bound
  · have result := eq_proof_trans (eq_proof_trans lproof middle) (eq_proof_symm rproof)
    simp only [xw,yw,registry_word_length] at result
    apply eq_proof_weaken result
    unfold polynomialCompareCost
    omega

end PvsNP.CNF.ResolutionProof
