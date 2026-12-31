import PvsNP.AffineTripleScan

/-! Repeat triple coverage inference after each forced affine cut.
Every stage preserves the residual Boolean predicate exactly. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Triple
def select (n : Nat) (p : Space) (es : Events) : Events :=
  if ready n p es then es else Triple.compress n es

theorem select_info {n : Nat} (p : Space) {es : Events} (he : Valid n es) :
    Valid n (select n p es) ∧ (select n p es).length≤es.length ∧
    (∀ a : Bits,a.length=n → hit (select n p es) a=hit es a) := by
  unfold select
  split
  · exact ⟨he,Nat.le_refl _,fun _ _ => rfl⟩
  · obtain ⟨h1,h2,_,h4⟩ := Triple.compress_info he
    exact ⟨h1,h2,h4⟩

/-- At most one dimension is removed per recursive step. The residual
problem is retained on fuel exhaustion, so all budgets are sound. -/
def infer (n : Nat) : Nat → Problem → Option Problem
  | 0,p => some p
  | fuel+1,(p,es) =>
    let cs := select n p es
    if cs.any (fun s => s.key==p.key) then none
    else match candidate n p cs with
      | none => some (p,cs)
      | some t => infer n fuel (t,restrict n t cs)

theorem infer_info {n : Nat} (fuel : Nat) {p : Problem}
    (hp : p.Valid n) :
    ResultValid n (infer n fuel p) ∧
      ∀ a : Bits,a.length=n → result (infer n fuel p) a=allowed p a := by
  induction fuel generalizing p with
  | zero =>
    exact ⟨fun q e => by cases e; exact hp,fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨p,es⟩ := p
    obtain ⟨hv,_,hex⟩ := select_info p hp.2
    have same : ∀ a : Bits,a.length=n → allowed (p,select n p es) a=allowed (p,es) a := by
      intro a len
      unfold allowed
      rw [hex a len]
    rw [infer]
    split
    next e =>
      refine ⟨fun q h => by contradiction,?_⟩
      intro a len
      obtain ⟨s,hs,key⟩ := List.any_eq_true.mp e
      exact ((same a len).symm.trans (equal_forbidden hp.1 hv hs (beq_iff_eq.mp key) len)).symm
    next no =>
      cases e : candidate n p (select n p es) with
      | none =>
        refine ⟨fun q h => by cases h; exact ⟨hp.1,hv⟩,same⟩
      | some t =>
        obtain ⟨s,hs,d⟩ := candidate_exists e
        have ht := difference_valid hp.1 (hv s hs) d
        obtain ⟨v,h⟩ := ih (p:=(t,restrict n t (select n p es))) ⟨ht,restrict_valid ht hv⟩
        exact ⟨v,fun a len => (h a len).trans ((cut_allowed hp.1 hv hs d len).trans (same a len))⟩


def prepareTriple (n : Nat) (rs : System) (f : FormCNF) : Option Problem :=
  match normalizeSpace n rs with
  | none => none
  | some p => infer n (n+1) (p,restrict n p (events n f))

theorem prepare_triple_info {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    ResultValid n (prepareTriple n rs f) ∧
    ∀ a : Bits,a.length=n → result (prepareTriple n rs f) a=(systemTest rs a && testForms f a) := by
  unfold prepareTriple
  have he := events_valid hf
  cases e : normalizeSpace n rs with
  | none =>
    refine ⟨fun _ h => by contradiction,?_⟩
    intro a len
    have no : systemTest rs a=false := Bool.eq_false_iff.mpr
      (fun h => normalize_space_none hr e a len ((system_test_exact _ _).mp h))
    simp [result,no]
  | some p =>
    obtain ⟨hp,eq,dim⟩ := normalize_space_valid hr e
    have hv := restrict_valid hp he
    have hpr : Problem.Valid n (p,restrict n p (events n f)) := ⟨hp,hv⟩
    obtain ⟨v,exact⟩ := infer_info (n+1) hpr
    refine ⟨v,?_⟩
    intro a len
    have same : systemTest p.basis a=systemTest rs a :=
      Bool.eq_iff_iff.mpr (by simp only [system_test_exact]; exact eq a len)
    rw [exact a len]
    unfold allowed
    rw [restrict_exact hp he len,events_exact hf len,same]
    cases systemTest rs a <;> cases testForms f a <;> decide


def tripleCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  match prepareTriple n rs f with
  | none => 0
  | some p => fusedOrderedCount n p.1.basis (clauses p.2)

theorem triple_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    tripleCount n rs f=Int.ofNat (countForms n rs f) := by
  obtain ⟨hv,hex⟩ := prepare_triple_info hr hf
  unfold tripleCount
  cases e : prepareTriple n rs f with
  | none =>
    rw [count_forms_exact hr hf]
    have z : accepted n rs f=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hw,ok⟩ := List.mem_filter.mp ha
      have h := hex a (ParityProjection.word_length hw)
      rw [e] at h
      change false=(systemTest rs a && testForms f a) at h
      rw [ok] at h
      contradiction
    simp [z]
  | some p =>
    have hp := hv p e
    change fusedOrderedCount n p.1.basis (clauses p.2)=Int.ofNat (countForms n rs f)
    rw [fused_ordered_exact hp.1.1 (clauses_bounded hp.2),
      count_forms_exact hp.1.1 (clauses_bounded hp.2),count_forms_exact hr hf]
    congr 2
    apply List.filter_congr
    intro a ha
    have h := hex a (ParityProjection.word_length ha)
    rw [e] at h
    change allowed p a=(systemTest rs a && testForms f a) at h
    rw [clauses_exact]
    exact h

end PvsNP.CNF.Affine.Union.Triple
