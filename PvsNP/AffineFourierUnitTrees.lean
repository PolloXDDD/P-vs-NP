import PvsNP.AffineFourierGroups

/-! Closed groups of independent coordinate units contract to one
frequency. This is a general all-size statement about the subtree
boundary, not a small-instance experiment. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def unitClause (s : Bits) : List FormLiteral := [((s,false),false)]

theorem unit_orthogonal {n : Nat} {s t : Bits}
    (hs : s∈unitSeeds n) (ht : t∈unitSeeds n) :
    dot s t=(s==t) := by
  induction n generalizing s t with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp [dot,zero_replicate_dot]
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        simp [dot,zero_replicate_dot]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [dot,dot_right_zero]
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        have e := ih hu hv
        cases he : (u==v)
        · simp [dot,e,he]
        · have h := beq_iff_eq.mp he
          subst v
          simp [dot,e]

def UnitFormula (n : Nat) (f : FormCNF) : Prop :=
  ∀ c∈f,∃ s∈unitSeeds n,c=unitClause s

theorem unit_formula_bounded {n : Nat} {f : FormCNF} (h : UnitFormula n f) :
    FormBounded n f := by
  intro c hc l hl
  obtain ⟨s,hs,rfl⟩ := h c hc
  have e : l=((s,false),false) := by simpa [unitClause] using hl
  subst l
  exact Nat.le_of_eq (unit_seed_width hs)

theorem absent_unit_model {n : Nat} {f : FormCNF} {s : Bits}
    (h : UnitFormula n f) (hs : s∈unitSeeds n) (no : unitClause s∉f) :
    Model (homogeneous f) s := by
  intro r hr
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
  obtain ⟨u,hu,rfl⟩ := h c hc
  have eq : l=((u,false),false) := by simpa [unitClause] using hl
  subst l
  have ne : u≠s := fun e => no (e ▸ hc)
  change dot u s=false
  rw [unit_orthogonal hu hs]
  exact beq_eq_false_iff_ne.mpr ne

theorem disjoint_unit_support {n : Nat} {t : ClauseTree} {outside : FormCNF}
    (ht : UnitFormula n t.flatten) (ho : UnitFormula n outside)
    (disjoint : ∀ c∈t.flatten,c∉outside) :
    ∀ v∈t.contract n outside,v.1=List.replicate n false := by
  intro v hv
  have fit := contract_fits (unit_formula_bounded ht) outside v hv
  apply units_zero_word fit
  intro s hs
  by_cases e : unitClause s∈t.flatten
  · have m := absent_unit_model ho hs (disjoint _ e)
    have h := kept_compatible (unit_formula_bounded ho) (contract_kept n t outside)
    rw [dot_symm]
    exact h s (unit_seed_width hs) m v hv
  · have m := absent_unit_model ht hs e
    rw [dot_symm]
    exact contract_compatible n t outside s (unit_seed_width hs) m v hv

theorem disjoint_unit_width {n : Nat} {t : ClauseTree} {outside : FormCNF}
    (ht : UnitFormula n t.flatten) (ho : UnitFormula n outside)
    (disjoint : ∀ c∈t.flatten,c∉outside) :
    (t.contract n outside).length≤1 := by
  let p := t.contract n outside
  have nd : (p.map Prod.fst).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (contract_unique n t outside))
  have le := nd.length_le_of_subset (l₂:=[List.replicate n false]) (by
    intro s hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    simp [disjoint_unit_support ht ho disjoint v hv])
  simpa [p] using le


theorem unit_leaf_width {n : Nat} {s : Bits} (hs : s.length≤n) (outside : FormCNF) :
    ((ClauseTree.leaf (unitClause s)).contract n outside).length≤2 := by
  let c := unitClause s
  let p := clauseNumerator n c
  let q := rowNumerator n (s,false)
  have fit : BooleanPolynomial.Fits n p := by
    apply clause_numerator_fits
    intro l hl
    have e : l=((s,false),false) := by simpa [c,unitClause] using hl
    subst l
    exact hs
  have hq : BooleanPolynomial.Fits n q := row_numerator_fits hs
  have ev : ∀ a : Bits,a.length=n → eval a p=eval a q := by
    intro a len
    unfold p q
    rw [clause_numerator_eval,row_numerator_eval]
    change (2:Int)^1*DecisionDiagram.Branching.CoverTable.Signed.indicator
      (formClauseTest c a)=2*DecisionDiagram.Branching.CoverTable.Signed.indicator (rowTest (s,false) a)
    simp [c,unitClause,formClauseTest,evalForm,rowTest]
  have unique : BooleanPolynomial.Unique p := BooleanPolynomial.normalize_unique _
  have nd : (p.map Prod.fst).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr unique)
  have le := nd.length_le_of_subset (l₂:=q.map Prod.fst) (by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    apply Classical.byContradiction
    intro no
    have z := BooleanPolynomial.coefficient_absent (s:=v.1) (p:=q) (by
      intro w hw eq
      exact no (List.mem_map.mpr ⟨w,hw,eq⟩))
    have same := coefficient_ext (fit v hv) fit hq ev
    rw [BooleanPolynomial.coefficient_unique unique hv,z] at same
    have zz : v.2=0 := same
    exact (BooleanPolynomial.normalize_nonzero hv) zz)
  have len : p.length≤q.length := by simpa using le
  have qlen := row_length n (s,false)
  have cut : ((ClauseTree.leaf c).contract n outside).length≤p.length := List.length_filter_le _ _
  exact Nat.le_trans cut (Nat.le_trans len qlen)

end PvsNP.CNF.Affine.Fourier
