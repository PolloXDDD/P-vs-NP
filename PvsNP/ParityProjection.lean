import PvsNP.VariableElimination

/-! An exponential lower bound for exact parity projection in ordinary
CNF over the remaining variables. This is a representation lower
bound, not a runtime lower bound for SAT. -/
set_option autoImplicit false
namespace PvsNP.CNF.ParityProjection
open Residual (satisfies)
open VariableElimination (holds)

def parity : Bits → Bool
  | [] => false
  | b::w => Bool.xor b (parity w)

def value (w : Bits) (i : Nat) : Bool := w[i]?.getD false

def toggle (w : Bits) (i : Nat) : Bits := w.set i (!(value w i))

theorem toggle_length (w : Bits) (i : Nat) : (toggle w i).length=w.length := by
  simp [toggle]

theorem toggle_other (w : Bits) {i j : Nat} (h : i≠j) :
    value (toggle w i) j=value w j := by
  simp [value,toggle,List.getElem?_set_ne h]

theorem parity_toggle (w : Bits) (i : Nat) (h : i<w.length) :
    parity (toggle w i)=!(parity w) := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    cases i with
    | zero =>
      cases b <;> cases e : parity w <;> simp [toggle,value,parity,e]
    | succ i =>
      have lt : i<w.length := by simpa using h
      have eq : toggle (b::w) (i+1)=b::toggle w i := by simp [toggle,value]
      rw [eq]
      simp only [parity,ih i lt]
      cases b <;> cases parity w <;> decide

def words : Nat → List Bits
  | 0 => [[]]
  | n+1 => (words n).map (false::·) ++ (words n).map (true::·)

theorem words_length (n : Nat) : (words n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ]; omega

theorem word_length {n : Nat} {w : Bits} (h : w∈words n) : w.length=n := by
  induction n generalizing w with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    simp only [words,List.mem_append,List.mem_map] at h
    rcases h with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih hv]

theorem nodup_map_inj {α β : Type} {xs : List α} (h : xs.Nodup)
    (f : α → β) (inj : ∀ a b, f a=f b → a=b) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact h.imp (fun ne eq => ne (inj _ _ eq))

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨nodup_map_inj ih _ (by simp),nodup_map_inj ih _ (by simp),?_⟩
    intro a ha b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    simp

/-- Exactly one first bit gives odd parity for each possible tail. -/
def odds (n : Nat) : List Bits :=
  (words n).map fun w => (!(parity w))::w

theorem odds_length (n : Nat) : (odds n).length=2^n := by simp [odds,words_length]

theorem odds_nodup (n : Nat) : (odds n).Nodup :=
  nodup_map_inj (words_nodup n) _ (fun _ _ h => (List.cons.inj h).2)

theorem odds_spec {n : Nat} {w : Bits} (h : w∈odds n) : w.length=n+1 ∧ parity w=true := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  refine ⟨by simp [word_length hv],?_⟩
  cases e : parity v <;> simp [parity,e]

def RepresentsEven (n : Nat) (f : Formula) : Prop :=
  ∀ w : Bits, w.length=n → (satisfies (value w) f ↔ parity w=false)

theorem odd_rejects {n : Nat} {f : Formula} (rep : RepresentsEven n f)
    {w : Bits} (len : w.length=n) (odd : parity w=true) :
    ∃ c ∈ f, ¬ holds (value w) c := by
  apply Classical.byContradiction
  intro no
  have sat : satisfies (value w) f := fun c hc =>
    Classical.byContradiction fun bad => no ⟨c,hc,bad⟩
  have bad := (rep w len).mp sat
  rw [odd] at bad
  contradiction

theorem false_clause_mentions {n : Nat} {f : Formula} (rep : RepresentsEven n f)
    {w : Bits} (len : w.length=n) (odd : parity w=true)
    {c : Clause} (hc : c∈f) (bad : ¬ holds (value w) c)
    (i : Nat) (hi : i<n) : ∃ l∈c, l.index=i := by
  apply Classical.byContradiction
  intro no
  have even : parity (toggle w i)=false := by
    rw [parity_toggle w i (by omega),odd]
    rfl
  have sat := (rep (toggle w i) (by rw [toggle_length,len])).mpr even
  obtain ⟨l,hl,yes⟩ := sat c hc
  have ne : i≠l.index := fun eq => no ⟨l,hl,eq.symm⟩
  exact bad ⟨l,hl,(toggle_other w ne).symm.trans yes⟩

theorem fails_literal {w : Bits} {c : Clause} (bad : ¬ holds (value w) c)
    (l : Literal) (hl : l∈c) : value w l.index≠l.positive :=
  fun eq => bad ⟨l,hl,eq⟩

/-- Any clause falsified by an odd word must mention every input
variable; hence two distinct odd words cannot falsify that same clause. -/
theorem false_clause_unique {n : Nat} {f : Formula} (rep : RepresentsEven n f)
    {w v : Bits} (wl : w.length=n) (vl : v.length=n) (wo : parity w=true)
    {c : Clause} (hc : c∈f) (wb : ¬ holds (value w) c) (vb : ¬ holds (value v) c) :
    w=v := by
  apply List.ext_getElem (wl.trans vl.symm)
  intro i hi hj
  obtain ⟨l,hl,eq⟩ := false_clause_mentions rep wl wo hc wb i (by omega)
  have a := fails_literal wb l hl
  have b := fails_literal vb l hl
  rw [eq] at a b
  simp only [value,List.getElem?_eq_getElem hi,Option.getD_some] at a
  simp only [value,List.getElem?_eq_getElem hj,Option.getD_some] at b
  cases e1 : l.positive <;> cases e2 : w[i] <;> cases e3 : v[i] <;> simp_all

theorem parity_clause_lower (n : Nat) (f : Formula)
    (rep : RepresentsEven (n+1) f) : 2^n≤f.length := by
  classical
  let ws := odds n
  have existsClause (i : Fin ws.length) :
      ∃ c∈f, ¬ holds (value ws[i.val]) c := by
    have h := odds_spec (List.getElem_mem (l:=ws) i.isLt)
    exact odd_rejects rep h.1 h.2
  let pick (i : Fin ws.length) : Clause := Classical.choose (existsClause i)
  let cs := List.ofFn pick
  have sub : cs ⊆ f := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact (Classical.choose_spec (existsClause i)).1
  have distinct (i j : Fin ws.length) (ne : i≠j) : pick i≠pick j := by
    intro eq
    have a := Classical.choose_spec (existsClause i)
    have b := Classical.choose_spec (existsClause j)
    change pick i∈f ∧ ¬ holds (value ws[i.val]) (pick i) at a
    change pick j∈f ∧ ¬ holds (value ws[j.val]) (pick j) at b
    rw [←eq] at b
    have wi := odds_spec (List.getElem_mem (l:=ws) i.isLt)
    have wj := odds_spec (List.getElem_mem (l:=ws) j.isLt)
    have same := false_clause_unique rep wi.1 wj.1 wi.2 a.1 a.2 b.2
    have nodup := List.pairwise_iff_getElem.mp (odds_nodup n)
    have neq : i.val≠j.val := fun h => ne (Fin.ext h)
    have bad : ws[i.val]≠ws[j.val] := by
      rcases Nat.lt_or_gt_of_ne neq with lt | gt
      · exact nodup i.val j.val i.isLt j.isLt lt
      · exact fun e => nodup j.val i.val j.isLt i.isLt gt e.symm
    exact bad same
  have nd : cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [cs,List.getElem_ofFn]
    apply distinct
    intro eq
    have ev := congrArg Fin.val eq
    change i=j at ev
    omega
  have le := nd.length_le_of_subset sub
  simpa [cs,ws,odds_length] using le

end PvsNP.CNF.ParityProjection
