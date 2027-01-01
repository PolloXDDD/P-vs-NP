import PvsNP.BooleanPCSample

/-! Count events where every selected clause is entirely
contained in an offered neighbor mask. Failure of expansion
is covered by this union of events. The bound counts repeated
occurrences and does not assume independence of bad events. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open FiniteSampling
open Degree
open ParityProjection (value words)

theorem true_count_weight (s : Bits) : trueCount s=weight s := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [trueCount,weight,ih]

def insideMask (h : Bits) (c : Clause) : Bool :=
  c.all fun l => value h l.index

theorem mask_literal_pool_length {n : Nat} {h : Bits} (hl : h.length=n) :
    ((literalPool n).filter fun l => value h l.index).length=2*weight h := by
  unfold literalPool
  rw [List.filter_flatMap,List.length_flatMap]
  have e : ((List.range n).map fun i =>
      (([⟨i,false⟩,⟨i,true⟩] : List Literal).filter fun l => value h l.index).length)=
      (List.range n).map (fun i => 2*indicator (value h i)) := by
    apply List.map_congr_left
    intro i _
    cases b : value h i <;> simp [b,indicator]
  rw [e,sum_double,sum_indicator]
  change _=2*weight h
  rw [←hl,←mask_variables_length]
  rfl

theorem mask_clause_pool_length {n : Nat} {h : Bits} (hl : h.length=n) :
    ((clausePool n).filter (insideMask h)).length=8*(weight h)^3 := by
  change ((tuples (literalPool n) 3).filter fun c => c.all (fun l => value h l.index)).length=_
  rw [count_all_tuples,mask_literal_pool_length hl,Nat.mul_pow]

def containedEvent (s h : Bits) (f : Formula) : Bool :=
  selectedAll (insideMask h) s f

theorem contained_event_count {n m : Nat} {s h : Bits} (sl : s.length=m) (hl : h.length=n) :
    ((formulaPool n m).filter (containedEvent s h)).length=
      (8*(weight h)^3)^(weight s)*(8*n^3)^(m-weight s) := by
  unfold formulaPool containedEvent
  rw [←sl,count_selected_tuples,true_count_weight,mask_clause_pool_length hl,clause_pool_length]

def weightMasks (n k : Nat) : List Bits :=
  (words n).filter fun s => weight s==k

theorem weight_mask_mem {n k : Nat} {s : Bits} :
    s∈weightMasks n k ↔ s.length=n ∧ weight s=k := by
  constructor
  · intro h
    obtain ⟨hm,hk⟩ := List.mem_filter.mp h
    exact ⟨ParityProjection.word_length hm,beq_iff_eq.mp hk⟩
  · rintro ⟨l,k⟩
    exact List.mem_filter.mpr ⟨cube_member l,beq_iff_eq.mpr k⟩

theorem weight_mask_count (n k : Nat) : (weightMasks n k).length≤(n+1)^k := by
  have nd : (weightMasks n k).Nodup := List.Pairwise.filter _ (ParityProjection.words_nodup n)
  have sub : weightMasks n k⊆basis n k := by
    intro s hs
    obtain ⟨l,w⟩ := weight_mask_mem.mp hs
    exact (mem_basis n k s).mpr ⟨l,by omega⟩
  exact Nat.le_trans (nd.length_le_of_subset sub) (basis_count n k)

def badGroups (r : Nat) : List (Nat × Nat) :=
  ((List.range (r+1)).filter fun k => 0<k).flatMap fun k =>
    ((List.range (2*r+1)).filter fun h => 4*h<7*k).map fun h => (k,h)

theorem group_mem {r k h : Nat} :
    (k,h)∈badGroups r ↔ 0<k ∧ k≤r ∧ 4*h<7*k := by
  unfold badGroups
  constructor
  · intro hm
    obtain ⟨u,um,pm⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,vm,e⟩ := List.mem_map.mp pm
    have uk : u=k := congrArg Prod.fst e
    have vh : v=h := congrArg Prod.snd e
    subst u
    subst v
    simp at um vm
    omega
  · rintro ⟨kp,kr,hr⟩
    refine List.mem_flatMap.mpr ⟨k,by simp; omega,?_⟩
    refine List.mem_map.mpr ⟨h,by simp; omega,rfl⟩

def pairGroup (n m k h : Nat) : List (Bits × Bits) :=
  (weightMasks m k).flatMap fun s => (weightMasks n h).map fun u => (s,u)

theorem pair_group_mem {n m k h : Nat} {s u : Bits} :
    (s,u)∈pairGroup n m k h ↔ s∈weightMasks m k ∧ u∈weightMasks n h := by
  unfold pairGroup
  constructor
  · intro hm
    obtain ⟨a,am,pm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,bm,e⟩ := List.mem_map.mp pm
    have ak : a=s := congrArg Prod.fst e
    have bh : b=u := congrArg Prod.snd e
    exact ⟨ak ▸ am,bh ▸ bm⟩
  · rintro ⟨sm,um⟩
    exact List.mem_flatMap.mpr ⟨s,sm,List.mem_map.mpr ⟨u,um,rfl⟩⟩

theorem pair_group_length (n m k h : Nat) :
    (pairGroup n m k h).length=(weightMasks m k).length*(weightMasks n h).length := by
  simp [pairGroup,List.length_flatMap,sum_const]

def badPairs (n m r : Nat) : List (Bits × Bits) :=
  (badGroups r).flatMap fun g => pairGroup n m g.1 g.2

def badSample (n m r : Nat) (f : Formula) : Bool :=
  (badPairs n m r).any fun p => containedEvent p.1 p.2 f

theorem bad_pairs_mem {n m r : Nat} {s h : Bits} :
    (s,h)∈badPairs n m r ↔
      s.length=m ∧ h.length=n ∧ 0<weight s ∧ weight s≤r ∧ 4*weight h<7*weight s := by
  unfold badPairs
  constructor
  · intro hm
    obtain ⟨g,gm,pm⟩ := List.mem_flatMap.mp hm
    obtain ⟨sm,hm⟩ := pair_group_mem.mp pm
    obtain ⟨sl,sw⟩ := weight_mask_mem.mp sm
    obtain ⟨hl,hw⟩ := weight_mask_mem.mp hm
    have g' := group_mem.mp gm
    exact ⟨sl,hl,by omega,by omega,by omega⟩
  · rintro ⟨sl,hl,sp,sr,hr⟩
    refine List.mem_flatMap.mpr ⟨(weight s,weight h),group_mem.mpr ⟨sp,sr,hr⟩,?_⟩
    exact pair_group_mem.mpr ⟨weight_mask_mem.mpr ⟨sl,rfl⟩,weight_mask_mem.mpr ⟨hl,rfl⟩⟩

theorem neighbors_nodup (n : Nat) (f : Formula) (s : List Nat) :
    (neighbors n f s).Nodup := List.Pairwise.filter _ List.nodup_range

theorem failed_expansion_bad_sample {n m r : Nat} {f : Formula}
    (fm : f∈formulaPool n m) (bad : ¬BoundaryExpansion n f r 1 2) :
    badSample n m r f=true := by
  classical
  have e : ∃ s,SmallSet f r s ∧ 2*(boundaryList n f s).length<s.length := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro s sm
    have h : ¬2*(boundaryList n f s).length<s.length := fun lt => no ⟨s,sm,lt⟩
    simp only [Nat.one_mul]
    omega
  obtain ⟨s,sm,lt⟩ := e
  obtain ⟨flen,width,bd⟩ := formula_pool_mem.mp fm
  let H := neighbors n f s
  let sb := indexMask m s
  let hb := indexMask n H
  have sr : ∀ j∈s,j<m := fun j hj => by rw [←flen]; exact sm.2.1 j hj
  have sw : weight sb=s.length := index_mask_weight sm.1 sr
  have hw : weight hb=H.length :=
    index_mask_weight (neighbors_nodup _ _ _) (fun i hi => (mem_neighbors.mp hi).1)
  have small := failed_half_small_neighbors (n := n) sm.1
    (fun j hj => Nat.le_of_eq (width _ (clause_at_mem (sm.2.1 j hj)))) lt
  change 4*H.length<7*s.length at small
  have rle := sm.2.2
  apply List.any_eq_true.mpr
  refine ⟨(sb,hb),bad_pairs_mem.mpr ⟨index_mask_length _ _,index_mask_length _ _,by omega,by omega,by omega⟩,?_⟩
  apply selected_all_of_at ((index_mask_length m s).trans flen.symm)
  intro j c bit ref
  have val : value sb j=true := by change sb[j]?=some true at bit; simp [value,bit]
  have jl : j<m := by rw [←flen]; exact (List.getElem?_eq_some_iff.mp ref).1
  have sj : j∈s := by
    change value (indexMask m s) j=true at val
    rw [index_mask_value jl] at val
    exact List.contains_iff_mem.mp val
  have ce : clauseAt f j=c := by simp [clauseAt,ref]
  apply List.all_eq_true.mpr
  intro l hl
  have lm : l∈clauseAt f j := ce ▸ hl
  have li := all_occurrences_in_neighbors bd sm.2.1 sj lm
  have lr := (mem_neighbors.mp li).1
  change value (indexMask n H) l.index=true
  rw [index_mask_value lr]
  exact List.contains_iff_mem.mpr li

def badBound (n m r : Nat) : Nat :=
  ((badPairs n m r).map fun p =>
    (8*(weight p.2)^3)^(weight p.1)*(8*n^3)^(m-weight p.1)).sum

def groupContribution (n m k h : Nat) : Nat :=
  (weightMasks m k).length*(weightMasks n h).length*
    (8*h^3)^k*(8*n^3)^(m-k)

theorem sum_flatmap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum=(xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem bad_bound_grouped (n m r : Nat) :
    badBound n m r=((badGroups r).map fun g => groupContribution n m g.1 g.2).sum := by
  unfold badBound badPairs
  rw [sum_flatmap]
  congr 1
  apply List.map_congr_left
  intro g _
  have eq : ((pairGroup n m g.1 g.2).map fun p =>
      (8*(weight p.2)^3)^(weight p.1)*(8*n^3)^(m-weight p.1))=
      (pairGroup n m g.1 g.2).map (fun _ => (8*g.2^3)^g.1*(8*n^3)^(m-g.1)) := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨hs,hh⟩ := pair_group_mem.mp hp
    rw [(weight_mask_mem.mp hs).2,(weight_mask_mem.mp hh).2]
  rw [eq,sum_const,pair_group_length,groupContribution]
  ac_rfl

theorem bad_groups_length (r : Nat) : (badGroups r).length≤(r+1)*(2*r+1) := by
  unfold badGroups
  rw [List.length_flatMap]
  have le := sum_le_sum ((List.range (r+1)).filter fun k => 0<k)
    (fun k => (((List.range (2*r+1)).filter fun h => 4*h<7*k).map fun h => (k,h)).length)
    (fun _ => 2*r+1)
    (by intro k _; rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by simp))
  rw [sum_const] at le
  exact Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.le_trans (List.length_filter_le _ _) (by simp)))

theorem bad_sample_bound (n m r : Nat) :
    ((formulaPool n m).filter (badSample n m r)).length≤badBound n m r := by
  have le := filter_any_le (formulaPool n m) (badPairs n m r) (fun p f => containedEvent p.1 p.2 f)
  change ((formulaPool n m).filter (badSample n m r)).length≤_ at le
  have eq : ((badPairs n m r).map fun p =>
    ((formulaPool n m).filter (containedEvent p.1 p.2)).length)=
      (badPairs n m r).map (fun p => (8*(weight p.2)^3)^(weight p.1)*(8*n^3)^(m-weight p.1)) := by
    apply List.map_congr_left
    intro p hp
    have info := bad_pairs_mem.mp hp
    exact contained_event_count info.1 info.2.1
  rw [eq] at le
  exact le

/-- A numerical upper bound on the two bad event sets is
sufficient for simultaneous unsatisfiability and expansion.
No probabilistic axiom or asymptotic premise is introduced. -/
theorem exists_expanding_unsat {n m r : Nat}
    (budget : 2^n*(7*n^3)^m+badBound n m r<(8*n^3)^m) :
    ∃ f, f∈formulaPool n m ∧ ¬Satisfiable f ∧ BoundaryExpansion n f r 1 2 := by
  classical
  have le := filter_or_le (formulaPool n m) (sampledSat n) (badSample n m r)
  have a := satisfiable_sample_bound n m
  have b := bad_sample_bound n m r
  have strict : ( (formulaPool n m).filter fun f => sampledSat n f || badSample n m r f).length<
      (formulaPool n m).length := by rw [formula_pool_length]; omega
  apply Classical.byContradiction
  intro no
  have all : ∀ f∈formulaPool n m,(sampledSat n f || badSample n m r f)=true := by
    intro f hf
    have bound := (formula_pool_mem.mp hf).2.2
    cases sat : sampledSat n f
    · have unsat : ¬Satisfiable f := by
        intro s
        have h := (sampled_sat_iff bound).mpr s
        rw [sat] at h
        contradiction
      have exp : ¬BoundaryExpansion n f r 1 2 := fun h => no ⟨f,hf,unsat,h⟩
      simpa [sat] using failed_expansion_bad_sample hf exp
    · simp
  rw [List.filter_eq_self.mpr all] at strict
  omega

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
