import PvsNP.AffineFourierPeriodOracleFamily

/-! An adaptive deterministic decision tree can ask any bit word.
Only the answers to those queries are visible; the input CNF is
not. Even on the explicit zero/one-dimensional family, detecting a
nonzero period requires all nonzero directions on the trivial case. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def zeroOracle (n : Nat) (k : Bits) : Bool := k==zeroWord n
def pairOracle (v k : Bits) : Bool := (k==zeroWord v.length) || (k==v)

theorem zero_oracle_exact {n : Nat} {k : Bits} (hk : k.length=n) :
    zeroOracle n k=true ↔ SemanticPeriod n (zeroPoint n) k := by
  rw [zero_point_period_iff hk]
  simp [zeroOracle]

theorem pair_oracle_exact {v k : Bits} (hk : k.length=v.length) :
    pairOracle v k=true ↔ SemanticPeriod v.length (twoPoint v) k := by
  rw [two_point_period_iff hk]
  simp [pairOracle]

inductive PeriodTree where
  | answer : Bool → PeriodTree
  | query : Bits → PeriodTree → PeriodTree → PeriodTree

def PeriodTree.run (oracle : Bits → Bool) : PeriodTree → Bool
  | .answer b => b
  | .query k no yes => if oracle k then yes.run oracle else no.run oracle

def PeriodTree.trace (oracle : Bits → Bool) : PeriodTree → List Bits
  | .answer _ => []
  | .query k no yes => k::if oracle k then yes.trace oracle else no.trace oracle

theorem tree_transcript_agrees (t : PeriodTree) (p q : Bits → Bool)
    (h : ∀ k∈t.trace p,p k=q k) :
    t.run p=t.run q := by
  induction t with
  | answer b => rfl
  | query k no yes ihNo ihYes =>
    have eq := h k (by simp [PeriodTree.trace])
    cases e : p k with
    | false =>
      have eq' : q k=false := eq.symm.trans e
      simp only [PeriodTree.run,e,eq',Bool.false_eq_true,ite_false]
      apply ihNo
      intro x hx
      exact h x (by simp [PeriodTree.trace,e,hx])
    | true =>
      have eq' : q k=true := eq.symm.trans e
      simp only [PeriodTree.run,e,eq',ite_true]
      apply ihYes
      intro x hx
      exact h x (by simp [PeriodTree.trace,e,hx])

theorem pair_only_differs_at {n : Nat} {v k : Bits} (hv : v.length=n) (h : k≠v) :
    zeroOracle n k=pairOracle v k := by
  simp [zeroOracle,pairOracle,hv,h]

def nonzeroWords (n : Nat) : List Bits := (words n).filter (fun w => w != zeroWord n)

theorem mem_nonzero_words {n : Nat} {v : Bits} :
    v∈nonzeroWords n ↔ v.length=n ∧ v≠zeroWord n := by
  constructor
  · intro h
    obtain ⟨hw,hne⟩ := List.mem_filter.mp h
    exact ⟨ParityProjection.word_length hw,by simpa using hne⟩
  · rintro ⟨hl,hn⟩
    apply List.mem_filter.mpr
    exact ⟨by rw [←hl]; exact InterfaceTable.mem_words v,by simpa using hn⟩

theorem nonzero_words_nodup (n : Nat) : (nonzeroWords n).Nodup :=
  (ParityProjection.words_nodup n).filter _

theorem nonzero_words_length (n : Nat) : (nonzeroWords n).length=2^n-1 := by
  have z : zeroWord n∈words n := by
    have e := InterfaceTable.mem_words (zeroWord n)
    simpa [zeroWord] using e
  have eq : nonzeroWords n=(words n).erase (zeroWord n) := by
    exact ((ParityProjection.words_nodup n).erase_eq_filter (zeroWord n)).symm
  rw [eq,List.length_erase_of_mem z,ParityProjection.words_length]

/-- Correctness only on a singleton and each two-point formula is
already sufficient for the oracle lower bound. -/
def DetectsNonzero (n : Nat) (t : PeriodTree) : Prop :=
  t.run (zeroOracle n)=false ∧
    ∀ v∈nonzeroWords n,t.run (pairOracle v)=true

theorem oracle_must_query {n : Nat} {t : PeriodTree} (h : DetectsNonzero n t) :
    ∀ v∈nonzeroWords n,v∈t.trace (zeroOracle n) := by
  intro v hv
  apply Classical.byContradiction
  intro absent
  have e := tree_transcript_agrees t (zeroOracle n) (pairOracle v) (by
    intro k hk
    exact pair_only_differs_at (mem_nonzero_words.mp hv).1 (by
      intro eq
      exact absent (eq ▸ hk)))
  rw [h.1,h.2 v hv] at e
  contradiction

theorem oracle_query_lower_bound {n : Nat} {t : PeriodTree} (h : DetectsNonzero n t) :
    2^n-1≤(t.trace (zeroOracle n)).length := by
  have le := (nonzero_words_nodup n).length_le_of_subset (oracle_must_query h)
  rwa [nonzero_words_length] at le

def exhaustivePeriodTree : List Bits → PeriodTree
  | [] => .answer false
  | k::ks => .query k (exhaustivePeriodTree ks) (.answer true)

theorem exhaustive_run (ks : List Bits) (o : Bits → Bool) :
    (exhaustivePeriodTree ks).run o=ks.any o := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases e : o k <;> simp [exhaustivePeriodTree,PeriodTree.run,e,ih]

theorem exhaustive_trace (ks : List Bits) (o : Bits → Bool) (h : ∀ k∈ks,o k=false) :
    (exhaustivePeriodTree ks).trace o=ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [exhaustivePeriodTree,PeriodTree.trace,h k (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem exhaustive_detects (n : Nat) : DetectsNonzero n (exhaustivePeriodTree (nonzeroWords n)) := by
  constructor
  · rw [exhaustive_run]
    apply List.any_eq_false.mpr
    intro k hk
    simp [zeroOracle,(mem_nonzero_words.mp hk).2]
  · intro v hv
    rw [exhaustive_run]
    exact List.any_eq_true.mpr ⟨v,hv,by simp [pairOracle]⟩

theorem exhaustive_lower_bound_tight (n : Nat) :
    ((exhaustivePeriodTree (nonzeroWords n)).trace (zeroOracle n)).length=2^n-1 := by
  rw [exhaustive_trace,nonzero_words_length]
  intro k hk
  simp [zeroOracle,(mem_nonzero_words.mp hk).2]

end PvsNP.CNF.Affine.Fourier
