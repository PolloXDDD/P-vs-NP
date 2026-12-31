import PvsNP.AffineFourierMemoBudget

/-! Exact local memo-table accounting: each new key is inserted
once, with no eviction. The total charged work is controlled
by the number of distinct keys, not the number of fibers. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def tableKeys (table : MemoTable) : List FormCNF := table.map Prod.fst

theorem memo_query_keys (strong : Bool) (n : Nat) (k : ClauseTree → MemoMeasured)
    (t : ClauseTree) (table : MemoTable) (key : FormCNF) :
    key∈tableKeys (memoQuery strong n k t table).2 ↔
      key=memoKey strong n t.flatten ∨ key∈tableKeys table := by
  simp only [memoQuery]
  cases e : table.find? (fun e => e.1==memoKey strong n t.flatten) with
  | none => simp [tableKeys]
  | some v =>
    have hm := List.mem_of_find?_eq_some e
    have yes : (v.1==memoKey strong n t.flatten)=true :=
      List.find?_some (p:=fun e : FormCNF × Solved => e.1==memoKey strong n t.flatten) e
    have eq := beq_iff_eq.mp yes
    change key∈tableKeys table ↔ _
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact List.mem_map.mpr ⟨v,hm,eq.trans h.symm⟩
      · exact h

theorem memo_query_keys_nodup (strong : Bool) (n : Nat) (k : ClauseTree → MemoMeasured)
    (t : ClauseTree) (table : MemoTable) (h : (tableKeys table).Nodup) :
    (tableKeys (memoQuery strong n k t table).2).Nodup := by
  simp only [memoQuery]
  cases e : table.find? (fun e => e.1==memoKey strong n t.flatten) with
  | none =>
    change (memoKey strong n t.flatten::tableKeys table).Nodup
    refine List.nodup_cons.mpr ⟨?_,h⟩
    intro hm
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hm
    have no := List.find?_eq_none.mp e v hv
    simp [eq] at no
  | some v => exact h

def queriedKeys (strong : Bool) (p : Plan) (l r : ClauseTree) (ws : List Bits) : List FormCNF :=
  ws.flatMap fun w => [memoKey strong p.freeCount (fiberTree p w l).flatten,
    memoKey strong p.freeCount (fiberTree p w r).flatten]

theorem memo_fibers_keys (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) (ws : List Bits) (table : MemoTable) (key : FormCNF) :
    key∈tableKeys (memoFibers strong p l r k ws table).2 ↔
      key∈queriedKeys strong p l r ws ∨ key∈tableKeys table := by
  induction ws generalizing table with
  | nil => simp [memoFibers,queriedKeys]
  | cons w ws ih =>
    let x := memoQuery strong p.freeCount k (fiberTree p w l) table
    let y := memoQuery strong p.freeCount k (fiberTree p w r) x.2
    change key∈tableKeys (memoFibers strong p l r k ws y.2).2 ↔ _
    rw [ih]
    change (key∈queriedKeys strong p l r ws ∨
      key∈tableKeys (memoQuery strong p.freeCount k (fiberTree p w r)
        (memoQuery strong p.freeCount k (fiberTree p w l) table).2).2) ↔ _
    rw [memo_query_keys,memo_query_keys]
    simp only [queriedKeys,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun h => by
      rcases h with h | h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr h,
      fun h => by
      rcases h with ((h | h) | h) | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))⟩

theorem memo_fibers_keys_nodup (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) (ws : List Bits) (table : MemoTable)
    (h : (tableKeys table).Nodup) :
    (tableKeys (memoFibers strong p l r k ws table).2).Nodup := by
  induction ws generalizing table with
  | nil => exact h
  | cons w ws ih =>
    exact ih _ (memo_query_keys_nodup strong _ k _ _
      (memo_query_keys_nodup strong _ k _ _ h))

theorem memo_fibers_distinct_keys (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) (ws : List Bits) (table : MemoTable)
    (h : (tableKeys table).Nodup) :
    (memoFibers strong p l r k ws table).2.length=
      (queriedKeys strong p l r ws++tableKeys table).eraseDups.length := by
  have q := memo_fibers_keys_nodup strong p l r k ws table h
  have nd := PvsNP.CutRank.nodup_unique (queriedKeys strong p l r ws++tableKeys table)
  have perm : (tableKeys (memoFibers strong p l r k ws table).2).Perm
      (queriedKeys strong p l r ws++tableKeys table).eraseDups := by
    apply (List.perm_ext_iff_of_nodup q nd).mpr
    intro key
    rw [memo_fibers_keys,List.mem_eraseDups,List.mem_append]
  simpa [tableKeys] using perm.length_eq

theorem memo_query_growth (strong : Bool) (n : Nat) (k : ClauseTree → MemoMeasured)
    (t : ClauseTree) (table : MemoTable) (B : Nat) (h : (k t).queries≤B) :
    (memoQuery strong n k t table).1.queries+B*table.length≤
      B*(memoQuery strong n k t table).2.length := by
  simp only [memoQuery]
  cases table.find? (fun e => e.1==memoKey strong n t.flatten) with
  | none =>
    change (k t).queries+B*table.length≤B*(table.length+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  | some v => simp

theorem memo_fibers_growth (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) (ws : List Bits) (table : MemoTable) (B : Nat)
    (hk : ∀ w∈ws,(k (fiberTree p w l)).queries≤B ∧ (k (fiberTree p w r)).queries≤B) :
    (memoFibers strong p l r k ws table).1.queries+B*table.length≤
      B*(memoFibers strong p l r k ws table).2.length := by
  induction ws generalizing table with
  | nil => simp [memoFibers,MemoMeasured.no]
  | cons w ws ih =>
    let x := memoQuery strong p.freeCount k (fiberTree p w l) table
    let y := memoQuery strong p.freeCount k (fiberTree p w r) x.2
    have a := memo_query_growth strong p.freeCount k (fiberTree p w l) table B (hk w (by simp)).1
    have b := memo_query_growth strong p.freeCount k (fiberTree p w r) x.2 B (hk w (by simp)).2
    change x.1.queries+B*table.length≤B*x.2.length at a
    change y.1.queries+B*x.2.length≤B*y.2.length at b
    have c := ih y.2 (fun v hv => hk v (by simp [hv]))
    change x.1.queries+y.1.queries+(memoFibers strong p l r k ws y.2).1.queries+B*table.length≤
      B*(memoFibers strong p l r k ws y.2).2.length
    omega

/-- From an empty table, if each uncached child costs at most B,
the local memoized query charge is at most B times the exact
number of distinct queried keys. -/
theorem memo_fibers_distinct_budget (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) (ws : List Bits) (B : Nat)
    (hk : ∀ w∈ws,(k (fiberTree p w l)).queries≤B ∧ (k (fiberTree p w r)).queries≤B) :
    (memoFibers strong p l r k ws []).1.queries≤
      B*(queriedKeys strong p l r ws).eraseDups.length := by
  have h := memo_fibers_growth strong p l r k ws [] B hk
  rw [memo_fibers_distinct_keys strong p l r k ws [] (by simp [tableKeys])] at h
  simpa [tableKeys] using h

end PvsNP.CNF.Affine.Fourier
