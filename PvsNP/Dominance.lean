import PvsNP.CoverTransport

/-! Exact maximal-mask search. Dominance preserves accepting extensions,
but does not imply a polynomial frontier bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable

theorem union_comm (a b : Bits) : union a b=union b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change (x || y)::union xs ys=(y || x)::union ys xs
      rw [Bool.or_comm x y,ih]

theorem union_assoc (a b c : Bits) : union (union a b) c=union a (union b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b <;> cases c <;> try rfl
    rename_i y ys z zs
    change ((x || y) || z)::union (union xs ys) zs=(x || (y || z))::union xs (union ys zs)
    rw [Bool.or_assoc,ih]

theorem union_idem (a : Bits) : union a a=a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (x || x)::union xs xs=x::xs
    rw [Bool.or_self,ih]

def Below (a b : Bits) : Prop := union a b=b
instance (a b : Bits) : Decidable (Below a b) := inferInstanceAs (Decidable (union a b=b))

theorem below_refl (a : Bits) : Below a a := union_idem a
theorem below_trans {a b c : Bits} (h : Below a b) (k : Below b c) : Below a c := by
  unfold Below at *
  rw [←k, ←union_assoc, h]
theorem below_antisymm {a b : Bits} (h : Below a b) (k : Below b a) : a=b := by
  unfold Below at *
  rw [union_comm, h] at k
  exact k.symm
theorem below_join (r : Bits) {a b : Bits} (h : Below a b) :
    Below (union r a) (union r b) := by
  unfold Below at *
  rw [union_assoc, ←union_assoc a r b, union_comm a r, union_assoc r a b, h,
    ←union_assoc, union_idem]

theorem below_accepts {a b : Bits} (h : Below a b) (ok : a.all id=true) :
    b.all id=true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => contradiction
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change (x || y)::union xs ys=y::ys at h
      have hh := List.cons.inj h
      simp only [List.all_cons,id_eq,Bool.and_eq_true] at ok ⊢
      exact ⟨by simpa [ok.1] using hh.1.symm, ih hh.2 ok.2⟩

def insertMax (a : Bits) (xs : List Bits) : List Bits :=
  if xs.any (fun b => decide (Below a b)) then xs
  else a::xs.filter (fun b => !decide (Below b a))

def prune : List Bits → List Bits
  | [] => []
  | a::as => insertMax a (prune as)

theorem insert_subset {a b : Bits} {xs : List Bits} (h : b ∈ insertMax a xs) :
    b=a ∨ b∈xs := by
  unfold insertMax at h
  split at h
  · exact Or.inr h
  · simp only [List.mem_cons,List.mem_filter] at h
    exact h.imp id And.left

theorem insert_dominates (a b : Bits) (xs : List Bits) (h : b=a ∨ b∈xs) :
    ∃ c ∈ insertMax a xs, Below b c := by
  unfold insertMax
  split
  next d =>
    rcases h with rfl | h
    · obtain ⟨c,hc,hac⟩ := List.any_eq_true.mp d
      exact ⟨c,hc,of_decide_eq_true hac⟩
    · exact ⟨b,h,below_refl b⟩
  next d =>
    by_cases le : Below b a
    · exact ⟨a,by simp,le⟩
    · have hb : b∈xs := h.resolve_left (fun e => le (e ▸ below_refl a))
      exact ⟨b,by simp [hb,le],below_refl b⟩

theorem prune_subset {a : Bits} {xs : List Bits} (h : a∈prune xs) : a∈xs := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rcases insert_subset h with e | m
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (ih m))

theorem prune_dominates {a : Bits} {xs : List Bits} (h : a∈xs) :
    ∃ b∈prune xs, Below a b := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e | m
    · exact insert_dominates b a (prune bs) (Or.inl e)
    · obtain ⟨c,hc,hac⟩ := ih m
      obtain ⟨d,hd,hcd⟩ := insert_dominates b c (prune bs) (Or.inr hc)
      exact ⟨d,hd,below_trans hac hcd⟩

def Antichain (xs : List Bits) : Prop :=
  xs.Pairwise (fun a b => ¬ Below a b ∧ ¬ Below b a)

theorem insert_antichain (a : Bits) {xs : List Bits} (h : Antichain xs) :
    Antichain (insertMax a xs) := by
  unfold insertMax
  split
  · exact h
  next d =>
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      have m := List.mem_filter.mp hb
      constructor
      · intro le
        apply d
        exact List.any_eq_true.mpr ⟨b,m.1,decide_eq_true le⟩
      · intro le
        simpa [le] using m.2
    · exact h.filter _

theorem prune_antichain (xs : List Bits) : Antichain (prune xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih => exact insert_antichain a ih

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable

def expand (r : Row) (xs : List Bits) : List Bits :=
  xs.flatMap fun a => [union (choice r false) a,union (choice r true) a]

theorem mem_expand {r : Row} {xs : List Bits} {a : Bits} :
    a∈expand r xs ↔ ∃ b : Bool, ∃ z∈xs, a=union (choice r b) z := by
  simp only [expand,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨z,hz,h⟩
    rcases h with h | h
    · exact ⟨false,z,hz,h⟩
    · exact ⟨true,z,hz,h⟩
  · rintro ⟨b,z,hz,h⟩
    cases b
    · exact ⟨z,hz,Or.inl h⟩
    · exact ⟨z,hz,Or.inr h⟩

def rawFrontier (m : Nat) : List Row → List Bits
  | [] => [List.replicate m false]
  | r::rs => expand r (rawFrontier m rs)

def maximalFrontier (m : Nat) : List Row → List Bits
  | [] => [List.replicate m false]
  | r::rs => prune (expand r (maximalFrontier m rs))

theorem raw_exact (m : Nat) (rs : List Row) (a : Bits) :
    a∈rawFrontier m rs ↔ ∃ bs : Bits, bs.length=rs.length ∧ a=collect m rs bs := by
  induction rs generalizing a with
  | nil =>
    constructor
    · intro h
      exact ⟨[],rfl,by simpa [rawFrontier,collect] using h⟩
    · rintro ⟨bs,_,h⟩
      cases bs <;> simpa [rawFrontier,collect] using h
  | cons r rs ih =>
    rw [rawFrontier,mem_expand]
    constructor
    · rintro ⟨b,z,hz,e⟩
      obtain ⟨bs,len,eq⟩ := (ih z).mp hz
      exact ⟨b::bs,by simp [len],by simp [collect,e,eq]⟩
    · rintro ⟨bs,len,eq⟩
      cases bs with
      | nil => simp at len
      | cons b bs =>
        exact ⟨b,collect m rs bs,(ih _).mpr ⟨bs,by simpa using len,rfl⟩,eq⟩

theorem maximal_subset (m : Nat) (rs : List Row) {a : Bits}
    (h : a∈maximalFrontier m rs) : a∈rawFrontier m rs := by
  induction rs generalizing a with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨b,z,hz,e⟩ := mem_expand.mp (prune_subset h)
    exact mem_expand.mpr ⟨b,z,ih hz,e⟩

theorem maximal_dominates (m : Nat) (rs : List Row) {a : Bits}
    (h : a∈rawFrontier m rs) : ∃ z∈maximalFrontier m rs, Below a z := by
  induction rs generalizing a with
  | nil => exact ⟨a,h,below_refl a⟩
  | cons r rs ih =>
    obtain ⟨b,z,hz,e⟩ := mem_expand.mp h
    obtain ⟨w,hw,le⟩ := ih hz
    have hm : union (choice r b) w∈expand r (maximalFrontier m rs) :=
      mem_expand.mpr ⟨b,w,hw,rfl⟩
    obtain ⟨v,hv,le'⟩ := prune_dominates hm
    exact ⟨v,hv,below_trans (e ▸ below_join (choice r b) le) le'⟩

theorem maximal_antichain (m : Nat) (rs : List Row) :
    Antichain (maximalFrontier m rs) := by
  cases rs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons r rs => exact prune_antichain _

def solveMaximal (m : Nat) (rs : List Row) : Bool :=
  (maximalFrontier m rs).any (fun a => a.all id)

theorem solveMaximal_correct (m : Nat) (rs : List Row) :
    solveMaximal m rs=true ↔ Nonempty m rs := by
  rw [solveMaximal,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,ok⟩
    obtain ⟨bs,len,e⟩ := (raw_exact m rs a).mp (maximal_subset m rs ha)
    exact ⟨bs,len,by unfold accepts; rw [←e]; exact ok⟩
  · rintro ⟨bs,len,ok⟩
    obtain ⟨a,ha,le⟩ := maximal_dominates m rs ((raw_exact m rs _).mpr ⟨bs,len,rfl⟩)
    exact ⟨a,ha,below_accepts le ok⟩

theorem solveMaximal_cnf (f : Formula) :
    solveMaximal f.length (compile f (canonicalOrder f))=true ↔ Satisfiable f :=
  (solveMaximal_correct _ _).trans (canonical_nonempty f)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable
