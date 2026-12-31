import PvsNP.AffineFourierUnitTrees

/-! A concrete all-size low-width tree for the previously exponential
duplicate-unit family. Every complete pair/group has an exterior
disjoint in coordinate masks. Only the two individual leaves can
retain the pair's nonzero mode. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def pairedClause (s : Bits) : ClauseTree := .node (.leaf (unitClause s)) (.leaf (unitClause s))

def pairChain : List Bits → ClauseTree
  | [] => .empty
  | s::ss => .node (pairedClause s) (pairChain ss)

theorem pair_chain_flatten (ss : List Bits) :
    (pairChain ss).flatten=ss.flatMap (fun s => [unitClause s,unitClause s]) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change unitClause s::unitClause s::(pairChain ss).flatten=_
    rw [ih]
    rfl

theorem pair_chain_mem {ss : List Bits} {c : List FormLiteral}
    (h : c∈(pairChain ss).flatten) : ∃ s∈ss,c=unitClause s := by
  rw [pair_chain_flatten] at h
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
  exact ⟨s,hs,by simpa using hm⟩

theorem pair_chain_units {n : Nat} {ss : List Bits} (h : ∀ s∈ss,s∈unitSeeds n) :
    UnitFormula n (pairChain ss).flatten := by
  intro c hc
  obtain ⟨s,hs,e⟩ := pair_chain_mem hc
  exact ⟨s,h s hs,e⟩

theorem unit_clause_inj {s t : Bits} (h : unitClause s=unitClause t) : s=t := by
  simpa [unitClause] using h

theorem units_cat {n : Nat} {f g : FormCNF} (hf : UnitFormula n f)
    (hg : UnitFormula n g) : UnitFormula n (f++g) :=
  fun c hc => (List.mem_append.mp hc).elim (hf c) (hg c)

theorem measured_node_cases {n : Nat} {outside : FormCNF} {l r : ClauseTree}
    {x : NodeRecord} (hx : x∈(measureTree n outside (.node l r)).records) :
    x.state=(ClauseTree.node l r).contract n outside ∨
      x∈(measureTree n (outside++r.flatten) l).records ∨
      x∈(measureTree n (outside++l.flatten) r).records := by
  unfold measureTree at hx
  rcases List.mem_cons.mp hx with e | hm
  · apply Or.inl
    have eq := congrArg NodeRecord.state e
    change x.state=(measureTree n outside (.node l r)).state at eq
    rw [measured_state] at eq
    exact eq
  · exact Or.inr (List.mem_append.mp hm)

theorem measured_leaf_state {n : Nat} {outside : FormCNF} {c : List FormLiteral}
    {x : NodeRecord} (hx : x∈(measureTree n outside (.leaf c)).records) :
    x.state=(ClauseTree.leaf c).contract n outside := by
  have e : x=⟨[c],outside,(ClauseTree.leaf c).contract n outside,0,0⟩ := by
    simpa [measureTree] using hx
  exact congrArg NodeRecord.state e

theorem pair_records {n : Nat} {s : Bits} {outside : FormCNF}
    (hs : s∈unitSeeds n) (ho : UnitFormula n outside) (no : unitClause s∉outside)
    {x : NodeRecord} (hx : x∈(measureTree n outside (pairedClause s)).records) :
    x.state.length≤2 := by
  have hu : UnitFormula n (pairedClause s).flatten := by
    intro c hc
    have e : c=unitClause s := by simpa [pairedClause,ClauseTree.flatten] using hc
    exact ⟨s,hs,e⟩
  have dis : ∀ c∈(pairedClause s).flatten,c∉outside := by
    intro c hc
    have e : c=unitClause s := by simpa [pairedClause,ClauseTree.flatten] using hc
    rwa [e]
  have root := disjoint_unit_width hu ho dis
  have leaf := unit_leaf_width (Nat.le_of_eq (unit_seed_width hs)) (outside++[unitClause s])
  rcases measured_node_cases hx with e | hm | hm
  · rw [e]
    exact Nat.le_trans root (by decide)
  · rw [measured_leaf_state hm]
    exact leaf
  · rw [measured_leaf_state hm]
    exact leaf

theorem pair_chain_records {n : Nat} {ss : List Bits} {outside : FormCNF}
    (h : ∀ s∈ss,s∈unitSeeds n) (nd : ss.Nodup) (ho : UnitFormula n outside)
    (no : ∀ s∈ss,unitClause s∉outside) {x : NodeRecord}
    (hx : x∈(measureTree n outside (pairChain ss)).records) : x.state.length≤2 := by
  induction ss generalizing outside x with
  | nil =>
    have e : x=⟨[],outside,(ClauseTree.empty).contract n outside,0,0⟩ := by
      simpa [pairChain,measureTree] using hx
    subst x
    exact Nat.le_trans (disjoint_unit_width (by intro c h; contradiction) ho
      (by intro c h; contradiction)) (by decide)
  | cons s ss ih =>
    have hs := h s (by simp)
    have ht : ∀ u∈ss,u∈unitSeeds n := fun u hu => h u (by simp [hu])
    obtain ⟨notmem,tailNd⟩ := List.nodup_cons.mp nd
    have htUnits := pair_chain_units ht
    have hsUnits : UnitFormula n (pairedClause s).flatten := by
      intro c hc
      have e : c=unitClause s := by simpa [pairedClause,ClauseTree.flatten] using hc
      exact ⟨s,hs,e⟩
    have dis : ∀ c∈(pairChain (s::ss)).flatten,c∉outside := by
      intro c hc
      obtain ⟨u,hu,rfl⟩ := pair_chain_mem hc
      exact no u hu
    have root := disjoint_unit_width (pair_chain_units h) ho dis
    change x∈(measureTree n outside (.node (pairedClause s) (pairChain ss))).records at hx
    rcases measured_node_cases hx with e | hm | hm
    · rw [e]
      exact Nat.le_trans root (by decide)
    · have noS : unitClause s∉outside++(pairChain ss).flatten := by
        intro mem
        rcases List.mem_append.mp mem with hm | hm
        · exact no s (by simp) hm
        · obtain ⟨u,hu,e⟩ := pair_chain_mem hm
          exact notmem (unit_clause_inj e ▸ hu)
      exact pair_records hs (units_cat ho htUnits) noS hm
    · have noTail : ∀ u∈ss,unitClause u∉outside++(pairedClause s).flatten := by
        intro u hu mem
        rcases List.mem_append.mp mem with hm | hm
        · exact no u (by simp [hu]) hm
        · have e : unitClause u=unitClause s := by simpa [pairedClause,ClauseTree.flatten] using hm
          exact notmem (unit_clause_inj e ▸ hu)
      exact ih ht tailNd (units_cat ho hsUnits) noTail hm

theorem unit_seeds_nodup (n : Nat) : (unitSeeds n).Nodup := by
  induction n with
  | zero => simp [unitSeeds]
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨s,hs,e⟩ := List.mem_map.mp h
      simp at e
    · apply List.nodup_iff_pairwise_ne.mpr
      apply List.pairwise_map.mpr
      exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h e => h (List.cons.inj e).2)

theorem pair_chain_peak_two (n : Nat) {x : NodeRecord}
    (hx : x∈(measureTree n [] (pairChain (unitSeeds n))).records) :
    x.state.length≤2 :=
  pair_chain_records (fun _ h => h) (unit_seeds_nodup n)
    (by intro c h; contradiction) (by intro s hs h; contradiction) hx

theorem double_interleaved_perm {α : Type} (xs : List α) :
    (xs++xs).Perm (xs.flatMap (fun a => [a,a])) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a as ih =>
    change (a::(as++a::as)).Perm (a::a::(as.flatMap (fun a => [a,a])))
    exact (List.perm_middle.trans (ih.cons a)).cons a

theorem pair_chain_perm (n : Nat) :
    (zeroUnits n++zeroUnits n).Perm (pairChain (unitSeeds n)).flatten := by
  rw [pair_chain_flatten]
  have h := double_interleaved_perm ((unitSeeds n).map unitClause)
  change ((unitSeeds n).map unitClause++(unitSeeds n).map unitClause).Perm _
  simpa only [List.flatMap_map,Function.comp_def] using h

theorem pair_chain_count (n : Nat) :
    treeCount n (pairChain (unitSeeds n))=Int.ofNat (countForms n [] (zeroUnits n++zeroUnits n)) :=
  tree_count_perm (bounded_cat (zero_units_bounded n) (zero_units_bounded n)) (pair_chain_perm n)

end PvsNP.CNF.Affine.Fourier
