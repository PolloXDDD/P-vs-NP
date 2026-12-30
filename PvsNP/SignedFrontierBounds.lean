import PvsNP.SignedFrontier

/-! Bounds on explicit frontier state counts and coefficient mass.
These count mathematical data, not machine transitions. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def UniqueKeys (fs : Frontier) : Prop :=
  fs.Pairwise (fun a b => a.1≠b.1)

theorem add_unique {fs : Frontier} (h : UniqueKeys fs) (e : Entry) :
    UniqueKeys (addEntry e fs) := by
  induction fs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold addEntry
    split
    next same => exact List.pairwise_cons.mpr ⟨head,tail⟩
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases add_key hb with eq | ⟨c,hc,eq⟩
      · exact fun ne => diff (ne.trans eq)
      · exact fun ne => head c hc (ne.trans eq)

theorem consolidate_unique (fs : Frontier) : UniqueKeys (consolidate fs) := by
  induction fs with
  | nil => exact List.Pairwise.nil
  | cons e es ih => exact add_unique ih e

theorem compact_unique (fs : Frontier) : UniqueKeys (compact fs) :=
  List.Pairwise.filter liveEntry (consolidate_unique fs)

def mass : Frontier → Nat
  | [] => 0
  | e::es => e.2.natAbs+mass es

theorem add_mass (e : Entry) (fs : Frontier) :
    mass (addEntry e fs)≤e.2.natAbs+mass fs := by
  induction fs with
  | nil => simp [addEntry,mass]
  | cons a as ih =>
    unfold addEntry
    split
    · simp only [mass]
      have h := Int.natAbs_add_le a.2 e.2
      omega
    · simp only [mass]
      omega

theorem consolidate_mass (fs : Frontier) :
    mass (consolidate fs)≤mass fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact Nat.le_trans (add_mass e (consolidate es)) (Nat.add_le_add_left ih _)

theorem filter_mass (p : Entry → Bool) (fs : Frontier) :
    mass (fs.filter p)≤mass fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases h : p e <;> simp [mass,h] <;> omega

theorem compact_mass (fs : Frontier) : mass (compact fs)≤mass fs :=
  Nat.le_trans (filter_mass _ _) (consolidate_mass fs)

theorem raw_mass (rs : List Row) (fs : Frontier) :
    mass (rawAdvance rs fs)=2*mass fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    change e.2.natAbs+((-e.2).natAbs+mass (rawAdvance rs es))=2*(e.2.natAbs+mass es)
    rw [Int.natAbs_neg,ih]
    omega

theorem advance_mass (rs : List Row) (fs : Frontier) :
    mass (advance rs fs)≤2*mass fs := by
  unfold advance
  exact Nat.le_trans (compact_mass _) (Nat.le_of_eq (raw_mass rs fs))

theorem coefficient_le_mass {e : Entry} {fs : Frontier} (h : e∈fs) :
    e.2.natAbs≤mass fs := by
  induction fs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [mass]
    · have e := ih h
      simp only [mass]
      omega

def domainWords : Nat → List (List Domain)
  | 0 => [[]]
  | n+1 => (domainWords n).map ((true,false)::·)++
      (domainWords n).map ((false,true)::·)++
      (domainWords n).map ((true,true)::·)

theorem domainWords_length (n : Nat) : (domainWords n).length=3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [domainWords,ih,Nat.pow_succ]; omega

theorem domainWords_mem (ds : List Domain) (h : blocked ds=false) :
    ds∈domainWords ds.length := by
  induction ds with
  | nil => simp [domainWords]
  | cons d ds ih =>
    obtain ⟨x,y⟩ := d
    have hb : blocked ds=false := by
      change (!x && !y || blocked ds)=false at h
      cases b : blocked ds <;> simp_all
    cases x <;> cases y <;> simp_all [blocked,domainWords]

theorem compact_live {fs : Frontier} {e : Entry} (h : e∈compact fs) :
    e.2≠0 ∧ blocked e.1=false := by
  have h := (List.mem_filter.mp h).2
  simpa [liveEntry,Bool.and_eq_true] using h

theorem live_key_bound {rs : List Row} {fs : Frontier}
    (h : Aligned rs fs) (u : UniqueKeys fs)
    (live : ∀ e∈fs, blocked e.1=false) :
    fs.length≤3^rs.length := by
  have nd : (fs.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact u
  have sub : fs.map Prod.fst ⊆ domainWords rs.length := by
    intro ds hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    have b := domainWords_mem e.1 (live e he)
    rwa [h e he] at b
  have b := nd.length_le_of_subset sub
  simpa [domainWords_length] using b

theorem advance_cardinality {rs : List Row} {fs : Frontier}
    (h : Aligned rs fs) : (advance rs fs).length≤3^rs.length := by
  have b := live_key_bound (advance_aligned h) (compact_unique _)
    (fun e he => (compact_live he).2)
  simpa using b

/-- Coefficients after k processed columns have total absolute mass at
most 2^k times their initial mass, regardless of the number of keys. -/
def advanceMany : Nat → List Row → Frontier → Frontier
  | 0,_,fs => fs
  | k+1,rs,fs => advanceMany k (rs.map cutRow) (advance rs fs)

theorem advanceMany_mass (k : Nat) (rs : List Row) (fs : Frontier) :
    mass (advanceMany k rs fs)≤2^k*mass fs := by
  induction k generalizing rs fs with
  | zero => simp [advanceMany]
  | succ k ih =>
    change mass (advanceMany k (rs.map cutRow) (advance rs fs))≤_
    calc
      _≤2^k*mass (advance rs fs) := ih _ _
      _≤2^k*(2*mass fs) := Nat.mul_le_mul_left _ (advance_mass rs fs)
      _=2^(k+1)*mass fs := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem coefficient_bound (k : Nat) (rs : List Row) (e : Entry)
    (h : e∈advanceMany k rs [(fullDomains rs,1)]) : e.2.natAbs≤2^k := by
  have b := Nat.le_trans (coefficient_le_mass h) (advanceMany_mass k rs [(fullDomains rs,1)])
  simpa [mass] using b

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
