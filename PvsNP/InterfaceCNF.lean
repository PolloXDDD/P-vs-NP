import PvsNP.InterfaceTable

/-! Clause-to-table translation and a bounded-interface SAT algorithm.
The bounds count rows and full relation probes, not unit-cost
operations on an exponentially long integer or a machine-time theorem. -/
set_option autoImplicit false
namespace PvsNP.CNF.InterfaceTable
open Residual (satisfies)
open VariableElimination (holds)

def clauseScope (c : Clause) : List Nat :=
  (c.map Literal.index).eraseDups

def clauseTest (c : Clause) (a : Nat → Bool) : Bool :=
  c.any (fun l => a l.index == l.positive)

theorem clauseTest_exact (c : Clause) (a : Nat → Bool) :
    clauseTest c a=true ↔ holds a c := by
  simp [clauseTest,holds,List.any_eq_true]

theorem clauseTest_congr {c : Clause} {a b : Nat → Bool}
    (h : AgreeOn (clauseScope c) a b) : clauseTest c a=clauseTest c b := by
  apply Bool.eq_iff_iff.mpr
  rw [clauseTest_exact,clauseTest_exact]
  constructor <;> rintro ⟨l,hl,eq⟩
  · exact ⟨l,hl,(h l.index (by simp [clauseScope]; exact ⟨l,hl,rfl⟩)).symm.trans eq⟩
  · exact ⟨l,hl,(h l.index (by simp [clauseScope]; exact ⟨l,hl,rfl⟩)).trans eq⟩

def clauseTable (c : Clause) : Table :=
  tabulate (clauseScope c) (clauseTest c)

def compile (f : Formula) : List Table := f.map clauseTable

theorem clauseTable_exact (c : Clause) (a : Nat → Bool) :
    (clauseTable c).accepts a=true ↔ holds a c := by
  rw [clauseTable,tabulate_exact _ _ (fun _ _ h => clauseTest_congr h),clauseTest_exact]

theorem compile_exact (f : Formula) (a : Nat → Bool) :
    all (compile f) a=true ↔ satisfies a f := by
  simp [all,compile,List.all_eq_true,clauseTable_exact,satisfies,holds]

theorem compile_sat (f : Formula) :
    satisfiable (compile f) ↔ Satisfiable f := by
  simp only [satisfiable,Satisfiable]
  exact exists_congr (compile_exact f)

def solveCNF (f : Formula) : Bool := decideTables (compile f)

theorem solveCNF_correct (f : Formula) :
    solveCNF f=true ↔ Satisfiable f :=
  (decideTables_correct _).trans (compile_sat f)

theorem clauseTable_rows (c : Clause) :
    (clauseTable c).rows.length≤2^(clauseScope c).length := tabulate_rows _ _

/-- The maximum scope of the fresh projected relations along a chosen
    variable order, measured *after* one variable has been eliminated. -/
def Bounded (w : Nat) : List Nat → List Table → Prop
  | [],_ => True
  | x::xs,ts =>
    (boundary x (bucket x ts)).length≤w ∧ Bounded w xs (step x ts)

/-- Count a conservative number of table-membership probes for each
    projection: every enumerated boundary row, both extensions, every
    factor in the bucket, whether or not the implementation short-circuits. -/
def probes : List Nat → List Table → Nat
  | [],_ => 0
  | x::xs,ts =>
    2*2^(boundary x (bucket x ts)).length*(bucket x ts).length +
      probes xs (step x ts)

theorem step_count (x : Nat) (ts : List Table) :
    (step x ts).length≤ts.length+1 := by
  have h : (outside x ts).length≤ts.length := List.length_filter_le ..
  simp only [step,List.length_cons]
  omega

theorem bucket_count (x : Nat) (ts : List Table) :
    (bucket x ts).length≤ts.length := List.length_filter_le ..

theorem probes_bound {w : Nat} {xs : List Nat} {ts : List Table}
    (h : Bounded w xs ts) :
    probes xs ts ≤ 2*2^w*xs.length*(ts.length+xs.length) := by
  induction xs generalizing ts with
  | nil => simp [probes]
  | cons x xs ih =>
    obtain ⟨hw,ht⟩ := h
    have pow : 2^(boundary x (bucket x ts)).length≤2^w := Nat.pow_le_pow_right (by decide) hw
    have now : 2*2^(boundary x (bucket x ts)).length*(bucket x ts).length≤
        2*2^w*(ts.length+1+xs.length) := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left 2 pow
      · have bc := bucket_count x ts; omega
    have tail := ih ht
    have hc : (step x ts).length+xs.length≤ts.length+1+xs.length := by
      have bc := step_count x ts; omega
    have tail' := Nat.le_trans tail (Nat.mul_le_mul_left (2*2^w*xs.length) hc)
    have sum := Nat.add_le_add now tail'
    simp only [probes,List.length_cons]
    calc
      _ ≤ 2*2^w*(ts.length+1+xs.length) +
        2*2^w*xs.length*(ts.length+1+xs.length) := sum
      _ = 2*2^w*(xs.length+1)*(ts.length+(xs.length+1)) := by
        simp [Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem partition_count (x : Nat) (ts : List Table) :
    (bucket x ts).length+(outside x ts).length=ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases e : t.scope.contains x with
    | false =>
      change (List.filter (fun t => t.scope.contains x) (t::ts)).length +
        (List.filter (fun t => !t.scope.contains x) (t::ts)).length=_
      rw [List.filter_cons,List.filter_cons]
      simp only [e,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,List.length_cons]
      unfold bucket outside at ih
      omega
    | true =>
      change (List.filter (fun t => t.scope.contains x) (t::ts)).length +
        (List.filter (fun t => !t.scope.contains x) (t::ts)).length=_
      rw [List.filter_cons,List.filter_cons]
      simp only [e,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons]
      unfold bucket outside at ih
      omega

theorem step_partition (x : Nat) (ts : List Table) :
    (step x ts).length+(bucket x ts).length=ts.length+1 := by
  have h := partition_count x ts
  simp only [step,List.length_cons]
  omega

def consumed : List Nat → List Table → Nat
  | [],_ => 0
  | x::xs,ts => (bucket x ts).length+consumed xs (step x ts)

/-- Each step consumes its entire bucket and creates exactly one
    new factor. This accounting holds even for empty buckets. -/
theorem consumed_exact (xs : List Nat) (ts : List Table) :
    consumed xs ts+(eliminate xs ts).length=ts.length+xs.length := by
  induction xs generalizing ts with
  | nil => simp [consumed,eliminate]
  | cons x xs ih =>
    have a := ih (step x ts)
    have b := step_partition x ts
    simp only [consumed,eliminate,List.length_cons]
    omega

theorem probes_consumed {w : Nat} {xs : List Nat} {ts : List Table}
    (h : Bounded w xs ts) : probes xs ts≤2*2^w*consumed xs ts := by
  induction xs generalizing ts with
  | nil => simp [probes,consumed]
  | cons x xs ih =>
    have now : 2*2^(boundary x (bucket x ts)).length*(bucket x ts).length ≤
        2*2^w*(bucket x ts).length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide) h.1))
    have sum := Nat.add_le_add now (ih h.2)
    simpa only [probes,consumed,Nat.mul_add] using sum

/-- Sharper bound: since each factor is consumed at most once,
    bounded-width projection probes grow only linearly in the number
    of initial factors and elimination steps. Bucket lookup, row
    comparison and constructing scopes are not counted as probes. -/
theorem probes_linear {w : Nat} {xs : List Nat} {ts : List Table}
    (h : Bounded w xs ts) :
    probes xs ts≤2*2^w*(ts.length+xs.length) := by
  have bound := consumed_exact xs ts
  exact Nat.le_trans (probes_consumed h) (Nat.mul_le_mul_left _ (by omega))

def RowBound (w : Nat) (ts : List Table) : Prop :=
  ∀ t∈ts, t.rows.length≤2^w

theorem step_row_bound {w x : Nat} {ts : List Table}
    (h : RowBound w ts) (hw : (boundary x (bucket x ts)).length≤w) :
    RowBound w (step x ts) := by
  intro t ht
  rcases List.mem_cons.mp ht with eq | out
  · subst t
    exact Nat.le_trans (project_rows _ _) (Nat.pow_le_pow_right (by decide) hw)
  · exact h t (List.mem_filter.mp out).1

theorem eliminate_row_bound {w : Nat} {xs : List Nat} {ts : List Table}
    (h : RowBound w ts) (hb : Bounded w xs ts) : RowBound w (eliminate xs ts) := by
  induction xs generalizing ts with
  | nil => exact h
  | cons x xs ih => exact ih (step_row_bound h hb.1) hb.2

theorem compile_row_bound (f : Formula) (w : Nat)
    (h : ∀ c∈f, (clauseScope c).length≤w) : RowBound w (compile f) := by
  intro t ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  exact Nat.le_trans (clauseTable_rows c) (Nat.pow_le_pow_right (by decide) (h c hc))

/-- All neighbors survive in the first projected interface, independent
    of how few accepted rows the relation actually has. -/
def Adjacent (ts : List Table) (x y : Nat) : Prop :=
  ∃ t∈ts, x∈t.scope ∧ y∈t.scope

theorem boundary_neighbor {ts : List Table} {x y : Nat}
    (ne : y≠x) (h : Adjacent ts x y) :
    y∈boundary x (bucket x ts) := by
  obtain ⟨t,ht,hx,hy⟩ := h
  exact List.mem_filter.mpr ⟨mem_scopes.mpr
    ⟨t,List.mem_filter.mpr ⟨ht,List.contains_iff_mem.mpr hx⟩,hy⟩,by simp [ne]⟩

theorem clique_width {ts : List Table} {vs : List Nat} {x : Nat}
    (nd : vs.Nodup) (adj : ∀ y∈vs, Adjacent ts x y) :
    vs.length≤(boundary x (bucket x ts)).length+1 := by
  have sub : ∀ y∈vs.filter (· != x), y∈boundary x (bucket x ts) := by
    intro y hy
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hy
    exact boundary_neighbor (by simpa using ne) (adj y mem)
  have bound := List.Nodup.length_le_of_subset (nd.filter (· != x)) sub
  have len : vs.length≤(vs.filter (· != x)).length+1 := by
    clear adj sub bound
    induction vs with
    | nil => simp
    | cons y ys ih =>
      have nd' := List.nodup_cons.mp nd
      by_cases eq : y=x
      · subst y
        have filt : ys.filter (· != x)=ys :=
          List.filter_eq_self.mpr (fun i hi => by
            have ne : i≠x := fun e => nd'.1 (e ▸ hi)
            simp [ne])
        simp [filt]
      · have smaller := ih nd'.2
        have filt : (y::ys).filter (· != x)=y::ys.filter (· != x) := by
          rw [List.filter_cons]
          simp [eq]
        rw [filt]
        simp only [List.length_cons]
        omega
  omega
end PvsNP.CNF.InterfaceTable

namespace PvsNP.CNF.InterfaceTable
open Residual (satisfies)

/-- A trivially satisfiable positive 2-CNF whose primal graph is a clique.
    Dense interfaces are not evidence that the SAT instance is hard. -/
def completePositive (n : Nat) : Formula :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j => [⟨i,true⟩,⟨j,true⟩]

theorem completePositive_sat (n : Nat) : Satisfiable (completePositive n) := by
  refine ⟨fun _ => true,?_⟩
  intro c hc
  obtain ⟨i,hi,j,jh,rfl⟩ := by
    simpa only [completePositive,List.mem_flatMap,List.mem_map] using hc
  exact ⟨⟨i,true⟩,by simp,rfl⟩

theorem completePositive_adj {n x y : Nat} (hx : x<n) (hy : y<n) :
    Adjacent (compile (completePositive n)) x y := by
  let c : Clause := [⟨x,true⟩,⟨y,true⟩]
  have cm : c∈completePositive n := by
    apply List.mem_flatMap.mpr
    exact ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩
  refine ⟨clauseTable c,List.mem_map.mpr ⟨c,cm,rfl⟩,?_,?_⟩
  · simp [clauseTable,tabulate,clauseScope,c]
  · simp [clauseTable,tabulate,clauseScope,c]

theorem completePositive_width {n x : Nat} (hx : x<n) :
    n ≤ (boundary x (bucket x (compile (completePositive n)))).length+1 := by
  have h := clique_width (vs := List.range n) (x := x)
    List.nodup_range (fun y hy => completePositive_adj hx (List.mem_range.mp hy))
  simpa using h

/-- Every legal first choice in a complete primal graph needs at least
    n-1 projected coordinates, despite the explicit all-true witness. -/
theorem completePositive_order_bound {n x w : Nat} {xs : List Nat}
    (hx : x<n) (h : Bounded w (x::xs) (compile (completePositive n))) :
    n ≤ w+1 := by
  have b := completePositive_width hx
  have b' := h.1
  omega

def measuredWidth : List Nat → List Table → Nat
  | [],_ => 0
  | x::xs,ts => max (boundary x (bucket x ts)).length (measuredWidth xs (step x ts))

theorem measuredWidth_exact {xs : List Nat} {ts : List Table} {w : Nat} :
    Bounded w xs ts ↔ measuredWidth xs ts≤w := by
  induction xs generalizing ts with
  | nil => simp [Bounded,measuredWidth]
  | cons x xs ih => simp [Bounded,measuredWidth,ih,Nat.max_le]

end PvsNP.CNF.InterfaceTable
