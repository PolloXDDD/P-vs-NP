import PvsNP.AffineFourierCoordinates

/-! A dense coordinate family has a large spectral interface at
every balanced partition, even though diagonal clauses make its
satisfiability trivial. Dimension is not an unrestricted lower bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def edgeClause (s t : Bits) : List FormLiteral := [((s,false),false),((t,false),false)]

def allEdges (xs : List Bits) : FormCNF :=
  xs.flatMap fun s => xs.map (edgeClause s)

def activeUnits (n : Nat) (f : FormCNF) : List Bits :=
  (unitSeeds n).filter fun s => (homogeneous f).contains (s,false)

theorem edge_mem {xs : List Bits} {c : List FormLiteral} :
    c∈allEdges xs ↔ ∃ s∈xs,∃ t∈xs,c=edgeClause s t := by
  constructor
  · intro h
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨s,hs,t,ht,rfl⟩
  · rintro ⟨s,hs,t,ht,rfl⟩
    exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

theorem all_edges_length (xs : List Bits) : (allEdges xs).length=xs.length^2 := by
  rw [allEdges,flat_map_length_const _ _ xs.length (by intro s hs; simp),Nat.pow_succ,Nat.pow_one]

theorem edge_left {f : FormCNF} {s t : Bits} (h : edgeClause s t∈f) :
    (s,false)∈homogeneous f :=
  List.mem_flatMap.mpr ⟨edgeClause s t,h,by simp [edgeClause]⟩

theorem edge_right {f : FormCNF} {s t : Bits} (h : edgeClause s t∈f) :
    (t,false)∈homogeneous f :=
  List.mem_flatMap.mpr ⟨edgeClause s t,h,by simp [edgeClause]⟩

theorem dense_coordinate {n : Nat} {f : FormCNF} (h : f⊆allEdges (unitSeeds n)) :
    CoordinateFormula n f := by
  intro r hr
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hs,t,ht,rfl⟩ := edge_mem.mp (h hc)
  simp [edgeClause] at hm
  rcases hm with rfl | rfl <;> assumption

theorem edge_active {n : Nat} {f : FormCNF} {s t : Bits}
    (hs : s∈unitSeeds n) (ht : t∈unitSeeds n) (h : edgeClause s t∈f) :
    s∈activeUnits n f ∧ t∈activeUnits n f := by
  exact ⟨List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr (edge_left h)⟩,
    List.mem_filter.mpr ⟨ht,List.contains_iff_mem.mpr (edge_right h)⟩⟩

theorem edge_subset_active {n : Nat} {f : FormCNF} (h : f⊆allEdges (unitSeeds n)) :
    f⊆allEdges (activeUnits n f) := by
  intro c hc
  obtain ⟨s,hs,t,ht,rfl⟩ := edge_mem.mp (h hc)
  obtain ⟨hs',ht'⟩ := edge_active hs ht hc
  exact edge_mem.mpr ⟨s,hs',t,ht',rfl⟩

theorem edge_count_bound {n : Nat} {f : FormCNF}
    (h : f⊆allEdges (unitSeeds n)) (nd : f.Nodup) :
    f.length≤(activeUnits n f).length^2 := by
  simpa [all_edges_length] using nd.length_le_of_subset (edge_subset_active h)

theorem dense_cover {n : Nat} {f g : FormCNF}
    (h : allEdges (unitSeeds n)⊆f++g) :
    (∀ s∈unitSeeds n,s∈activeUnits n f) ∨ (∀ s∈unitSeeds n,s∈activeUnits n g) := by
  by_cases yes : ∀ s∈unitSeeds n,s∈activeUnits n f
  · exact Or.inl yes
  · right
    have wit : ∃ s∈unitSeeds n,s∉activeUnits n f := by
      apply Classical.byContradiction
      intro no
      apply yes
      intro s hs
      apply Classical.byContradiction
      intro bad
      exact no ⟨s,hs,bad⟩
    obtain ⟨s,hs,absent⟩ := wit
    intro t ht
    have hm := h (edge_mem.mpr ⟨s,hs,t,ht,rfl⟩)
    rcases List.mem_append.mp hm with hf | hg
    · exact False.elim (absent (edge_active hs ht hf).1)
    · exact (edge_active hs ht hg).2

theorem filtered_count_true (xs : List Bits) (p : Bits → Bool) :
    (xs.filter p).length=(xs.map p).count true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : p x <;> simp [e,ih]

theorem shared_map (xs : List Bits) (p q : Bits → Bool) :
    sharedFlags (xs.map p) (xs.map q)=xs.map (fun s => p s && q s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sharedFlags,ih]

theorem shared_full_left {n : Nat} {f g : FormCNF}
    (h : ∀ s∈unitSeeds n,s∈activeUnits n f) :
    (sharedFlags (flags n f) (flags n g)).count true=(activeUnits n g).length := by
  rw [flags,flags,shared_map,activeUnits,filtered_count_true]
  congr 1
  apply List.map_congr_left
  intro s hs
  have e := (List.mem_filter.mp (h s hs)).2
  simp only [e,Bool.true_and]

theorem shared_full_right {n : Nat} {f g : FormCNF}
    (h : ∀ s∈unitSeeds n,s∈activeUnits n g) :
    (sharedFlags (flags n f) (flags n g)).count true=(activeUnits n f).length := by
  rw [flags,flags,shared_map,activeUnits,filtered_count_true]
  congr 1
  apply List.map_congr_left
  intro s hs
  have e := (List.mem_filter.mp (h s hs)).2
  simp only [e,Bool.and_true]

/-- With a nonduplicated partition of the complete ordered-pair
family, the smaller clause side is bounded by the square of the
exact boundary rank. In particular a 1/3-balanced cut has
rank at least n/sqrt(3). -/
theorem dense_cut_rank {n : Nat} {f g : FormCNF}
    (hf : f⊆allEdges (unitSeeds n)) (hg : g⊆allEdges (unitSeeds n))
    (cover : allEdges (unitSeeds n)⊆f++g) (nf : f.Nodup) (ng : g.Nodup) :
    min f.length g.length≤(cutRank n [] f g)^2 := by
  rw [coordinate_cut_rank (dense_coordinate hf) (dense_coordinate hg)]
  rcases dense_cover cover with h | h
  · rw [shared_full_left h]
    exact Nat.le_trans (Nat.min_le_right _ _) (edge_count_bound hg ng)
  · rw [shared_full_right h]
    exact Nat.le_trans (Nat.min_le_left _ _) (edge_count_bound hf nf)

theorem edge_injective {s t u v : Bits} (h : edgeClause s t=edgeClause u v) :
    s=u ∧ t=v := by simpa [edgeClause] using h

theorem edge_product_nodup (xs ys : List Bits) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun s => ys.map (edgeClause s)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hx
    refine ⟨?_,ih nd,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact hy.imp (fun h e => h (edge_injective e).2)
    · intro a ha b hb eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      exact no ((edge_injective eq).1.symm ▸ hs)

theorem all_edges_nodup (n : Nat) : (allEdges (unitSeeds n)).Nodup :=
  edge_product_nodup _ _ (unit_seeds_nodup n) (unit_seeds_nodup n)

theorem dense_partition_rank {n : Nat} {f g : FormCNF}
    (h : (f++g).Perm (allEdges (unitSeeds n))) :
    min f.length g.length≤(cutRank n [] f g)^2 := by
  obtain ⟨nf,ng,_⟩ := List.nodup_append.mp (h.nodup_iff.mpr (all_edges_nodup n))
  exact dense_cut_rank (fun _ hc => h.mem_iff.mp (List.mem_append_left _ hc))
    (fun _ hc => h.mem_iff.mp (List.mem_append_right _ hc)) (fun _ hc => h.mem_iff.mpr hc) nf ng

/-- Tree cuts can be inspected without evaluating any coefficients. -/
def treeCuts (outside : FormCNF) (t : ClauseTree) : List (FormCNF × FormCNF) :=
  (t.flatten,outside)::match t with
  | .empty | .leaf _ => []
  | .node l r => treeCuts (outside++r.flatten) l++treeCuts (outside++l.flatten) r

theorem tree_cut_partition (t : ClauseTree) (outside : FormCNF) {f g : FormCNF}
    (h : (f,g)∈treeCuts outside t) :
    (f++g).Perm (t.flatten++outside) := by
  induction t generalizing outside with
  | empty =>
    have eq : (f,g)=([],outside) := by simpa [treeCuts,ClauseTree.flatten] using h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact List.Perm.refl _
  | leaf c =>
    have eq : (f,g)=([c],outside) := by simpa [treeCuts,ClauseTree.flatten] using h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact List.Perm.refl _
  | node l r il ir =>
    rcases List.mem_cons.mp h with eq | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact List.Perm.refl _
    · rcases List.mem_append.mp h with h | h
      · have e := il (outside++r.flatten) h
        change (f++g).Perm ((l.flatten++r.flatten)++outside)
        rw [List.append_assoc]
        exact e.trans ((List.perm_append_comm).append_left l.flatten)
      · have e := ir (outside++l.flatten) h
        change (f++g).Perm ((l.flatten++r.flatten)++outside)
        rw [←List.append_assoc] at e
        have p : ((r.flatten++outside)++l.flatten).Perm (l.flatten++(r.flatten++outside)) := List.perm_append_comm
        rw [←List.append_assoc] at p
        exact e.trans p

theorem balanced_cut_exists (t : ClauseTree) (outside : FormCNF) (k : Nat)
    (pos : 0<k) (large : k≤t.flatten.length) :
    ∃ f g,(f,g)∈treeCuts outside t ∧ k≤f.length ∧ f.length≤2*k := by
  induction t generalizing outside with
  | empty => simp [ClauseTree.flatten] at large; omega
  | leaf c =>
    refine ⟨[c],outside,by simp [treeCuts,ClauseTree.flatten],large,?_⟩
    simp
    omega
  | node l r il ir =>
    by_cases small : (ClauseTree.node l r).flatten.length≤2*k
    · exact ⟨_,_,by apply List.mem_cons_self,large,small⟩
    · have len : (ClauseTree.node l r).flatten.length=l.flatten.length+r.flatten.length := by
        simp [ClauseTree.flatten]
      by_cases h : k≤l.flatten.length
      · obtain ⟨f,g,hm,lo,hi⟩ := il (outside++r.flatten) h
        exact ⟨f,g,List.mem_cons.mpr (.inr (List.mem_append_left _ hm)),lo,hi⟩
      · have hr : k≤r.flatten.length := by omega
        obtain ⟨f,g,hm,lo,hi⟩ := ir (outside++l.flatten) hr
        exact ⟨f,g,List.mem_cons.mpr (.inr (List.mem_append_right _ hm)),lo,hi⟩

/-- Every binary contraction tree for the full ordered-pair family
has a cut with linearly growing rank: rank^2 >= floor(n^2/3). -/
theorem dense_tree_cut {n : Nat} {t : ClauseTree} (hn : 2≤n)
    (h : t.flatten.Perm (allEdges (unitSeeds n))) :
    ∃ f g,(f,g)∈treeCuts [] t ∧ n^2/3≤(cutRank n [] f g)^2 := by
  have len := h.length_eq
  rw [all_edges_length,unit_seeds_length] at len
  have hs : 4≤n^2 := by
    have z := Nat.pow_le_pow_left hn 2
    exact z
  let k := n^2/3
  obtain ⟨f,g,hm,lo,hi⟩ := balanced_cut_exists t [] k (by omega) (by omega)
  have e := tree_cut_partition t [] hm
  simp only [List.append_nil] at e
  have perm := e.trans h
  have lg := perm.length_eq
  rw [List.length_append,all_edges_length,unit_seeds_length] at lg
  have bound := dense_partition_rank perm
  refine ⟨f,g,hm,?_⟩
  have gg : k≤g.length := by omega
  exact Nat.le_trans (Nat.le_min.mpr ⟨lo,gg⟩) bound

theorem dense_test_exact {n : Nat} {a : Bits} (len : a.length=n) :
    testForms (allEdges (unitSeeds n)) a=true ↔ a=List.replicate n false := by
  constructor
  · intro h
    apply units_zero_word len
    intro s hs
    have q := List.all_eq_true.mp h (edgeClause s s) (edge_mem.mpr ⟨s,hs,s,hs,rfl⟩)
    simpa [edgeClause,evalForm] using q
  · intro e
    subst a
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨s,hs,t,ht,rfl⟩ := edge_mem.mp hc
    simp [edgeClause,evalForm,dot_right_zero]

theorem dense_count_one (n : Nat) : countForms n [] (allEdges (unitSeeds n))=1 := by
  have hf := coordinate_formula_bounded (dense_coordinate (n:=n) (f:=allEdges (unitSeeds n))
    (fun _ h => h))
  rw [count_forms_exact (by intro r hr; contradiction) hf]
  have e : (accepted n [] (allEdges (unitSeeds n))).Perm [List.replicate n false] := by
    apply (List.perm_ext_iff_of_nodup ((ParityProjection.words_nodup n).filter _) (by simp)).mpr
    intro a
    rw [List.mem_filter]
    simp only [systemTest,List.all_nil,Bool.true_and,List.mem_singleton]
    constructor
    · rintro ⟨hw,ha⟩
      exact (dense_test_exact (ParityProjection.word_length hw)).mp ha
    · intro eq
      subst a
      exact ⟨by simpa using InterfaceTable.mem_words (List.replicate n false),
        (dense_test_exact (by simp)).mpr rfl⟩
  exact e.length_eq

theorem measured_cuts (n : Nat) (outside : FormCNF) (t : ClauseTree) :
    ((measureTree n outside t).records.map fun x => (x.inside,x.outside))=treeCuts outside t := by
  induction t generalizing outside with
  | empty => rfl
  | leaf c => rfl
  | node l r il ir => simp [measureTree,treeCuts,il,ir,ClauseTree.flatten]

theorem dense_measured_cut {n : Nat} {t : ClauseTree} (hn : 2≤n)
    (h : t.flatten.Perm (allEdges (unitSeeds n))) :
    ∃ x∈(measureFast n [] t).records,n^2/3≤(cutRank n [] x.inside x.outside)^2 := by
  obtain ⟨f,g,hm,b⟩ := dense_tree_cut hn h
  rw [←measured_cuts n] at hm
  obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
  refine ⟨x,?_,?_⟩
  · rw [measure_fast_exact]
    exact hx
  · obtain ⟨e1,e2⟩ := Prod.mk.inj e
    simpa [e1,e2] using b

end PvsNP.CNF.Affine.Fourier
