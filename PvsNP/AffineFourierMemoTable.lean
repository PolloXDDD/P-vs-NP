import PvsNP.AffineFourierMemoLeaf

/-! Memoize exact conditional subproblems by a reduced formula.
A hit is sound even if the two tree shapes differ: the key preserves
the predicate, the count, and every satisfying word in the same
coordinate cube. No probabilistic fingerprint is used. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def memoKey (strong : Bool) (n : Nat) (f : FormCNF) : FormCNF :=
  if strong then reducedFormula n f else foldFormula f

theorem memo_key_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) (strong : Bool) :
    FormBounded n (memoKey strong n f) := by
  cases strong
  · exact fold_formula_bounded hf
  · exact reduced_formula_bounded hf

theorem memo_key_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f) (strong : Bool)
    {a : Bits} (len : a.length=n) :
    testForms (memoKey strong n f) a=testForms f a := by
  cases strong
  · exact fold_formula_exact f a
  · exact reduced_formula_exact hf len

theorem memo_key_count {n : Nat} {f : FormCNF} (hf : FormBounded n f) (strong : Bool) :
    countForms n [] (memoKey strong n f)=countForms n [] f := by
  rw [count_forms_exact (by intro r h; contradiction) (memo_key_bounded hf strong),
    count_forms_exact (by intro r h; contradiction) hf]
  apply congrArg List.length
  apply List.filter_congr
  intro a ha
  simp [memo_key_exact hf strong (ParityProjection.word_length ha)]

theorem memo_key_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) (strong : Bool)
    (z : Solved) : z.Correct n [] (memoKey strong n f) ↔ z.Correct n [] f := by
  have eq := memo_key_count hf strong
  constructor
  · intro h
    refine ⟨h.1.trans eq,?_,h.2.2⟩
    intro a e
    obtain ⟨len,rs,yes⟩ := h.2.1 a e
    exact ⟨len,rs,(memo_key_exact hf strong len) ▸ yes⟩
  · intro h
    refine ⟨h.1.trans eq.symm,?_,h.2.2⟩
    intro a e
    obtain ⟨len,rs,yes⟩ := h.2.1 a e
    exact ⟨len,rs,(memo_key_exact hf strong len).symm ▸ yes⟩

abbrev MemoTable := List (FormCNF × Solved)

def MemoValid (n : Nat) (table : MemoTable) : Prop :=
  ∀ e∈table,e.2.Correct n [] e.1

def memoQuery (strong : Bool) (n : Nat) (k : ClauseTree → MemoMeasured)
    (t : ClauseTree) (table : MemoTable) : MemoMeasured × MemoTable :=
  let key := memoKey strong n t.flatten
  match table.find? (fun e => e.1==key) with
  | some e => (⟨e.2,0,1⟩,table)
  | none =>
    let z := k t
    (z,(key,z.solved)::table)

theorem memo_query_correct {n : Nat} {t : ClauseTree} {table : MemoTable}
    (strong : Bool) (k : ClauseTree → MemoMeasured)
    (hf : FormBounded n t.flatten) (hk : (k t).solved.Correct n [] t.flatten)
    (hv : MemoValid n table) :
    (memoQuery strong n k t table).1.solved.Correct n [] t.flatten ∧
    MemoValid n (memoQuery strong n k t table).2 := by
  simp only [memoQuery]
  cases e : table.find? (fun e => e.1==memoKey strong n t.flatten) with
  | none =>
    refine ⟨hk,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact (memo_key_correct hf strong (k t).solved).mpr hk
    · exact hv u ht
  | some v =>
    have hm := List.mem_of_find?_eq_some e
    have yes : (v.1==memoKey strong n t.flatten)=true := List.find?_some (p:=fun e : FormCNF × Solved => e.1==memoKey strong n t.flatten) e
    have eq := beq_iff_eq.mp yes
    have h := hv v hm
    change v.1=memoKey strong n t.flatten at eq
    rw [eq] at h
    exact ⟨(memo_key_correct hf strong v.2).mp h,hv⟩

theorem memo_query_hit {n : Nat} {t : ClauseTree} {table : MemoTable}
    (strong : Bool) (k : ClauseTree → MemoMeasured) {e : FormCNF × Solved}
    (h : table.find? (fun e => e.1==memoKey strong n t.flatten)=some e) :
    (memoQuery strong n k t table).1.queries=0 ∧
      (memoQuery strong n k t table).1.hits=1 ∧
      (memoQuery strong n k t table).2=table := by
  simp [memoQuery,h]

end PvsNP.CNF.Affine.Fourier
