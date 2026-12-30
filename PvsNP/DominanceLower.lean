import PvsNP.Dominance

/-! Opposed singleton clauses force all complete coverage masks to be
incomparable. This is a lower bound on this exact frontier algorithm,
not a lower bound on deciding satisfiability. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable
open ParityProjection (words words_length word_length words_nodup nodup_map_inj)

def pairFormula (order : List Nat) : Formula :=
  order.flatMap fun i => [[⟨i,true⟩],[⟨i,false⟩]]

def pairMask : Bits → Bits
  | [] => []
  | b::bs => b::(!b)::pairMask bs

theorem pairMask_inj (a b : Bits) (h : pairMask a=pairMask b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp [pairMask] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      simp only [pairMask,List.cons.injEq] at h
      rw [h.1,ih ys h.2.2]

theorem pair_below {a b : Bits} (len : a.length=b.length)
    (le : Below (pairMask a) (pairMask b)) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      change (x || y)::(!x || !y)::union (pairMask xs) (pairMask ys)=
        y::(!y)::pairMask ys at le
      have head : x=y := by
        cases x <;> cases y <;> simp_all
      have tail : Below (pairMask xs) (pairMask ys) := (List.cons.inj (List.cons.inj le).2).2
      rw [head,ih (by simpa using len) tail]

theorem collect_as_map (f : Formula) (order : List Nat) (a : Nat → Bool) :
    collect f.length (compile f order) (order.map a)=
      f.map (fun c => order.any (fun i => hitAt c i (a i))) := by
  apply List.ext_getElem
  · simp [collect_length]
  · intro i hi hj
    have lt : i<f.length := by simpa [collect_length] using hi
    rw [List.getElem_map]
    exact collect_value f order a ⟨i,lt⟩

theorem singleton_hit (order : List Nat) (a : Nat → Bool) {i : Nat}
    (hi : i∈order) (b : Bool) :
    order.any (fun j => hitAt [⟨i,b⟩] j (a j))=(b==a i) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j,hj,h⟩
    simp [hitAt] at h
    obtain ⟨rfl,hb⟩ := h
    simp [hb]
  · intro h
    exact ⟨i,hi,by simpa [hitAt] using h⟩

theorem pair_map (order sub : List Nat) (a : Nat → Bool)
    (h : sub ⊆ order) :
    (pairFormula sub).map (fun c => order.any (fun i => hitAt c i (a i)))=
      pairMask (sub.map a) := by
  induction sub with
  | nil => rfl
  | cons i is ih =>
    have hi : i∈order := h (by simp)
    have hs : is ⊆ order := fun _ hm => h (List.mem_cons_of_mem i hm)
    change order.any (fun j => hitAt [⟨i,true⟩] j (a j))::
      order.any (fun j => hitAt [⟨i,false⟩] j (a j))::
      (pairFormula is).map (fun c => order.any (fun j => hitAt c j (a j)))=
      pairMask (a i::is.map a)
    rw [singleton_hit order a hi true,singleton_hit order a hi false, ih hs]
    cases a i <;> rfl

theorem pair_collect (order : List Nat) (nd : order.Nodup) {bs : Bits}
    (len : bs.length=order.length) :
    collect (pairFormula order).length (compile (pairFormula order) order) bs=pairMask bs := by
  let a := InterfaceTable.decode order bs
  have e : order.map a=bs := encode_decode nd len
  rw [←e,collect_as_map,pair_map order order a (fun _ h => h)]

def pairedFrontier (order : List Nat) : List Bits :=
  maximalFrontier (pairFormula order).length (compile (pairFormula order) order)

theorem pair_raw_characterization (order : List Nat) (nd : order.Nodup) (a : Bits) :
    a∈rawFrontier (pairFormula order).length (compile (pairFormula order) order) ↔
      ∃ w : Bits, w.length=order.length ∧ a=pairMask w := by
  rw [raw_exact]
  constructor
  · rintro ⟨w,len,e⟩
    have l : w.length=order.length := by simpa [compile] using len
    exact ⟨w,l,e.trans (pair_collect order nd l)⟩
  · rintro ⟨w,len,e⟩
    exact ⟨w,by simpa [compile] using len,e.trans (pair_collect order nd len).symm⟩

theorem pair_survives (order : List Nat) (nd : order.Nodup) {w : Bits}
    (len : w.length=order.length) : pairMask w∈pairedFrontier order := by
  have raw := (pair_raw_characterization order nd (pairMask w)).mpr ⟨w,len,rfl⟩
  obtain ⟨z,hz,le⟩ := maximal_dominates _ _ raw
  obtain ⟨v,lv,e⟩ := (pair_raw_characterization order nd z).mp (maximal_subset _ _ hz)
  have eq : w=v := pair_below (len.trans lv.symm) (e ▸ le)
  rwa [eq,←e]

theorem paired_frontier_exponential (order : List Nat) (nd : order.Nodup) :
    2^order.length≤(pairedFrontier order).length := by
  let masks := (words order.length).map pairMask
  have distinct : masks.Nodup := nodup_map_inj (words_nodup _) _ pairMask_inj
  have sub : masks ⊆ pairedFrontier order := by
    intro m hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    exact pair_survives order nd (word_length hw)
  have lower := distinct.length_le_of_subset sub
  simpa [masks,words_length] using lower

theorem pair_formula_length (order : List Nat) : (pairFormula order).length=2*order.length := by
  induction order with
  | nil => rfl
  | cons i is ih => simp [pairFormula] at ih ⊢; omega

theorem pair_unsat {order : List Nat} (hn : order≠[]) : ¬ Satisfiable (pairFormula order) := by
  rintro ⟨a,ha⟩
  cases order with
  | nil => contradiction
  | cons i is =>
    have h₁ := ha [⟨i,true⟩] (by simp [pairFormula])
    have h₂ := ha [⟨i,false⟩] (by simp [pairFormula])
    simp at h₁ h₂
    rw [h₁] at h₂
    contradiction

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable

theorem pair_literal_count (order : List Nat) : literalCount (pairFormula order)=2*order.length := by
  induction order with
  | nil => rfl
  | cons i is ih =>
    simp [pairFormula,literalCount] at ih ⊢
    omega

theorem pair_index_bound (n : Nat) :
    ∀ l∈(pairFormula (List.range n)).flatten, l.index≤n := by
  intro l h
  obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp h
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hc
  simp at he
  rcases he with rfl | rfl <;> simp at hl <;> subst l <;>
    exact Nat.le_of_lt (List.mem_range.mp hi)

theorem pair_code_bound (n : Nat) :
    (formulaCode (pairFormula (List.range n))).length+1≤4*n*n+10*n+1 := by
  have h := formula_length_le (pairFormula (List.range n)) n (pair_index_bound n)
  rw [pair_literal_count,pair_formula_length,List.length_range] at h
  have e : (2*n+4)*(2*n)+2*n=4*n*n+10*n := by
    rw [Nat.add_mul, Nat.mul_assoc 2 n, Nat.mul_comm n (2*n), ←Nat.mul_assoc]
    -- arithmetic with the shared square
    simp only [Nat.mul_assoc] at *
    omega
  omega

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable

theorem antichain_nodup {xs : List Bits} (h : Antichain xs) : xs.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  apply List.Pairwise.imp (R := fun a b => ¬ Below a b ∧ ¬ Below b a) _ h
  intro a b na eq
  subst b
  exact na.1 (below_refl a)

theorem paired_frontier_exact (order : List Nat) (nd : order.Nodup) :
    (pairedFrontier order).length=2^order.length := by
  apply Nat.le_antisymm _ (paired_frontier_exponential order nd)
  let masks := (ParityProjection.words order.length).map pairMask
  have subset : pairedFrontier order ⊆ masks := by
    intro a ha
    obtain ⟨w,len,e⟩ := (pair_raw_characterization order nd a).mp (maximal_subset _ _ ha)
    have mem := InterfaceTable.mem_words w
    rw [len] at mem
    exact List.mem_map.mpr ⟨w,mem,e.symm⟩
  have distinct : (pairedFrontier order).Nodup :=
    antichain_nodup (maximal_antichain _ _)
  have upper := distinct.length_le_of_subset subset
  simpa [masks,ParityProjection.words_length] using upper

theorem pair_code_power (t : Nat) :
    (formulaCode (pairFormula (List.range (2^t)))).length+1≤2^(2*t+4) := by
  let n := 2^t
  have p : 1≤n := Nat.one_le_pow _ _ (by decide)
  have h := pair_code_bound n
  have q : n≤n*n := by
    simpa using Nat.mul_le_mul_left n p
  have one : 1≤n*n := Nat.mul_le_mul p p
  have eq : 16*n*n=2^(2*t+4) := by
    unfold n
    rw [show 16=2^4 by decide, ←Nat.pow_add, ←Nat.pow_add]
    congr 1
    omega
  change (formulaCode (pairFormula (List.range n))).length+1≤_
  rw [←eq]
  have eq' : 16*n*n=4*n*n+10*(n*n)+2*(n*n) := by
    rw [Nat.mul_assoc 16 n, Nat.mul_assoc 4 n,←Nat.add_mul,←Nat.add_mul]
  rw [eq']
  omega

theorem no_polynomial_maximal_frontier (coef degree : Nat) :
    ∃ n, 0<n ∧ coef*((formulaCode (pairFormula (List.range n))).length+1)^degree <
      (pairedFrontier (List.range n)).length := by
  obtain ⟨t,ht⟩ := Grid.exp_beats_affine (2*degree) (coef+4*degree)
  let n := 2^t
  refine ⟨n,Nat.two_pow_pos _,?_⟩
  rw [paired_frontier_exact _ List.nodup_range,List.length_range]
  have code := pair_code_power t
  have coeff : coef≤2^coef := Nat.le_of_lt Nat.lt_two_pow_self
  have bound := Nat.mul_le_mul coeff (Nat.pow_le_pow_left code degree)
  change coef*((formulaCode (pairFormula (List.range n))).length+1)^degree≤
    2^coef*(2^(2*t+4))^degree at bound
  rw [←Nat.pow_mul,←Nat.pow_add] at bound
  have eq : coef+(2*t+4)*degree=2*degree*t+(coef+4*degree) := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm t degree,←Nat.mul_assoc]
    omega
  rw [eq] at bound
  exact Nat.lt_of_le_of_lt bound (Nat.pow_lt_pow_right (by decide) ht)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable
