import PvsNP.BooleanClosureEdgePolys

/-! A uniform degree-two obstruction for simple binary-clause graphs.
Each clause has distinct variables and no unordered variable pair is
used twice. The quadratic input signatures are private, and every
nonincident edge produces a private cubic overflow signature under a
fixed literal multiplier. Consequently the input span is already a
degree-two fixed point and cannot contain constant one. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open Affine (dot)

abbrev Edge := Literal × Literal

def edgesCNF (es : List Edge) : Formula := es.map fun e => [e.1,e.2]
def edgeRows (n : Nat) (es : List Edge) : List Poly := es.map fun e => reduce (clauseFalse n [e.1,e.2])
def edgeKey (n : Nat) (e : Edge) : Bits := indexMask n [e.1.index,e.2.index]
def tripleKey (n : Nat) (l : Literal) (e : Edge) : Bits := indexMask n [e.1.index,e.2.index,l.index]

def SimpleEdges (n : Nat) (es : List Edge) : Prop :=
  (∀ e∈es,e.1.index<n ∧ e.2.index<n ∧ e.1.index≠e.2.index) ∧
  (es.map (edgeKey n)).Nodup

theorem edge_rows_length (n : Nat) (es : List Edge) : (edgeRows n es).length=es.length := by simp [edgeRows]

theorem edge_rows_cap {n : Nat} {es : List Edge} (h : SimpleEdges n es) :
    ∀ p∈edgeRows n es,degreeOK n 2 p=true := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have b := h.1 e he
  apply cap_reduce
  apply clause_degree
  · intro l hl
    simp at hl
    rcases hl with rfl|rfl <;> exact (by first | exact b.1 | exact b.2.1)
  · exact Nat.le_refl _

theorem get_map_value {α : Type} (xs : List α) (f : α → Bool) {i : Nat} (hi : i<xs.length) :
    value (xs.map f) i=f xs[i] := by
  unfold value
  rw [List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

theorem coeff_column (bs : List Bits) (ps : List Poly) {j : Nat} (hj : j<bs.length) :
    (ps.map (coefficients bs)).map (value · j)=ps.map (fun p => odd (coefficient bs[j] p)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  exact get_map_value bs (fun s => odd (coefficient s p)) hj

theorem edge_key_inj {n : Nat} {es : List Edge} (h : SimpleEdges n es)
    {i j : Nat} (hi : i<es.length) (hj : j<es.length) :
    edgeKey n es[i]=edgeKey n es[j] ↔ i=j := by
  have nd := h.2
  have li : i<(es.map (edgeKey n)).length := by simpa using hi
  have lj : j<(es.map (edgeKey n)).length := by simpa using hj
  simpa only [List.getElem_map] using (nd.getElem_inj (hi := li) (hj := lj))

theorem pair_column {n : Nat} {es : List Edge} (h : SimpleEdges n es) {i : Nat} (hi : i<es.length) :
    ∃ (j : Nat) (hj : j<(basis n 2).length), (basis n 2)[j]=edgeKey n es[i] ∧
      (vectors n 2 (edgeRows n es)).map (value · j)=variableMask es.length i := by
  have e := h.1 es[i] (List.getElem_mem hi)
  have len : (edgeKey n es[i]).length=n := index_mask_length _ _
  have wt : weight (edgeKey n es[i])=2 := pair_mask_weight e.1 e.2.1 e.2.2
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem_basis n 2 _).mpr ⟨len,by omega⟩)
  refine ⟨j,hj,eq,?_⟩
  unfold vectors
  rw [coeff_column _ _ hj,edgeRows,List.map_map]
  apply value_ext (by simp [variable_mask_length])
  intro k
  by_cases hk : k<es.length
  · rw [get_map_value _ _ hk,variable_mask_value _ _ _ hk]
    have b := h.1 es[k] (List.getElem_mem hk)
    change odd (coefficient (basis n 2)[j] (reduce (clauseFalse n [es[k].1,es[k].2])))=_
    rw [eq,clause_top b.1 b.2.1 len wt]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    exact (edge_key_inj h hk hi).trans eq_comm
  · have out : (es.map ((fun p => odd (coefficient (basis n 2)[j] p)) ∘
        fun e => reduce (clauseFalse n [e.1,e.2]))).length≤k := by simp; omega
    have out' : (variableMask es.length i).length≤k := by rw [variable_mask_length]; omega
    simp [value,List.getElem?_eq_none out,List.getElem?_eq_none out']

theorem edges_independent {n : Nat} {es : List Edge} (h : SimpleEdges n es) :
    BasisOK n 2 (edgeRows n es) := by
  refine ⟨edge_rows_cap h,?_⟩
  intro w wl zero
  have len : w.length=es.length := by simpa [vectors,edgeRows] using wl
  apply value_ext (by simp [wl])
  intro i
  rw [value_zero]
  by_cases hi : i<es.length
  · obtain ⟨j,hj,eq,col⟩ := pair_column h hi
    have q := congrArg (fun a : Bits => value a j) zero
    rw [sum_value,value_zero,col,dot_variable_mask _ _ _ len hi] at q
    exact q
  · have le : w.length≤i := by omega
    simp [value,List.getElem?_eq_none le]

theorem constant_not_edge_span {n : Nat} {es : List Edge} (h : SimpleEdges n es) :
    ¬ InSpan n 2 (edgeRows n es) (constant n 1) := by
  rintro ⟨w,wl,eq⟩
  have len : w.length=es.length := by simpa [vectors,edgeRows] using wl
  have wz : w=List.replicate es.length false := by
    apply value_ext (by simp [len])
    intro i
    rw [value_zero]
    by_cases hi : i<es.length
    · obtain ⟨j,hj,key,col⟩ := pair_column h hi
      have q := congrArg (fun a : Bits => value a j) eq
      rw [sum_value,col,dot_variable_mask _ _ _ len hi] at q
      have e := h.1 es[i] (List.getElem_mem hi)
      have wt : weight (edgeKey n es[i])=2 := pair_mask_weight e.1 e.2.1 e.2.2
      have ne : List.replicate n false≠edgeKey n es[i] := by
        intro e
        rw [←e,weight_zero] at wt
        contradiction
      have rhs : value (coefficients (basis n 2) (constant n 1)) j=false := by
        rw [coefficients,get_map_value _ _ hj,key]
        simp [constant,coefficient,ne,odd_zero]
      exact q.trans rhs
    · have le : w.length≤i := by omega
      simp [value,List.getElem?_eq_none le]
  rw [wz,sum_zero] at eq
  have c : coefficients (basis n 2) (constant n 1)=List.replicate (basis n 2).length false := eq.symm
  have a := List.map_eq_replicate_iff.mp c (List.replicate n false) (zero_mem n 2)
  simp [constant,coefficient,odd_one] at a

theorem high_edge_column {n : Nat} {es : List Edge} {l : Literal} (h : SimpleEdges n es)
    (hl : l.index<n) {j : Nat} (hj : j<(highBasis n 2).length) :
    (highMatrix n 2 (edgeRows n es) l).map (value · j)=
      es.map (fun e => tripleKey n l e==(highBasis n 2)[j]) := by
  unfold highMatrix
  rw [coeff_column _ _ hj]
  unfold products edgeRows
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e he
  have b := h.1 e he
  obtain ⟨len,w⟩ := (high_basis_mem n 2 _).mp (List.getElem_mem hj)
  exact clause_product_top b.1 b.2.1 hl len w

theorem private_edge_column {n : Nat} {es : List Edge} {l : Literal} (h : SimpleEdges n es)
    (hl : l.index<n) {i : Nat} (hi : i<es.length)
    (outside : es[i].1.index≠l.index ∧ es[i].2.index≠l.index) :
    ∃ (j : Nat) (_hj : j<(highBasis n 2).length),
      (highMatrix n 2 (edgeRows n es) l).map (value · j)=variableMask es.length i := by
  have b := h.1 es[i] (List.getElem_mem hi)
  have len : (tripleKey n l es[i]).length=n := index_mask_length _ _
  have w : weight (tripleKey n l es[i])=3 :=
    triple_mask_weight b.1 b.2.1 hl b.2.2 outside.1 outside.2
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((high_basis_mem n 2 _).mpr ⟨len,w⟩)
  refine ⟨j,hj,?_⟩
  rw [high_edge_column h hl hj,eq]
  apply value_ext (by simp [variable_mask_length])
  intro k
  by_cases hk : k<es.length
  · rw [get_map_value _ _ hk,variable_mask_value _ _ _ hk]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    constructor
    · intro e
      have b' := h.1 es[k] (List.getElem_mem hk)
      have out : es[k].1.index≠l.index ∧ es[k].2.index≠l.index := by
        apply Classical.byContradiction
        intro no
        have inc : es[k].1.index=l.index ∨ es[k].2.index=l.index := by
          by_cases q : es[k].1.index=l.index
          · exact Or.inl q
          · by_cases r : es[k].2.index=l.index
            · exact Or.inr r
            · exact False.elim (no ⟨q,r⟩)
        have e' : tripleKey n l es[k]=edgeKey n es[k] := triple_incident inc
        rw [e'] at e
        have wt := pair_mask_weight b'.1 b'.2.1 b'.2.2
        change weight (edgeKey n es[k])=2 at wt
        rw [e,w] at wt
        contradiction
      have eq' : edgeKey n es[k]=edgeKey n es[i] :=
        triple_cancel out.1 out.2 outside.1 outside.2 e
      exact ((edge_key_inj h hk hi).mp eq').symm
    · rintro rfl
      rfl
  · have out : (es.map (fun e => tripleKey n l e==tripleKey n l es[i])).length≤k := by simp; omega
    have out' : (variableMask es.length i).length≤k := by rw [variable_mask_length]; omega
    simp [value,List.getElem?_eq_none out,List.getElem?_eq_none out']

theorem high_edge_length (n : Nat) (es : List Edge) (l : Literal) :
    (highMatrix n 2 (edgeRows n es) l).length=es.length := by simp [highMatrix,products,edgeRows]

theorem low_edge_length (n : Nat) (es : List Edge) (l : Literal) :
    (lowMatrix n 2 (edgeRows n es) l).length=es.length := by simp [lowMatrix,products,edgeRows]

theorem high_edge_row (n : Nat) (es : List Edge) (l : Literal) (i : Nat) (hi : i<es.length) :
    (highMatrix n 2 (edgeRows n es) l)[i]'(by simpa [high_edge_length] using hi)=
      coefficients (highBasis n 2) (mul (reduce (clauseFalse n [es[i].1,es[i].2])) (literalFalse n l)) := by
  simp [highMatrix,products,edgeRows]

theorem low_edge_row (n : Nat) (es : List Edge) (l : Literal) (i : Nat) (hi : i<es.length) :
    (lowMatrix n 2 (edgeRows n es) l)[i]'(by simpa [low_edge_length] using hi)=
      coefficients (basis n 2) (mul (reduce (clauseFalse n [es[i].1,es[i].2])) (literalFalse n l)) := by
  simp [lowMatrix,products,edgeRows]

theorem incident_high_zero {n : Nat} {es : List Edge} {l : Literal} (h : SimpleEdges n es)
    (hl : l.index<n) {i : Nat} (hi : i<es.length)
    (inc : es[i].1.index=l.index ∨ es[i].2.index=l.index) :
    (highMatrix n 2 (edgeRows n es) l)[i]'(by simpa [high_edge_length] using hi)=
      List.replicate (highBasis n 2).length false := by
  rw [high_edge_row n es l i hi]
  apply List.map_eq_replicate_iff.mpr
  intro s hs
  obtain ⟨len,w⟩ := (high_basis_mem n 2 s).mp hs
  have b := h.1 es[i] (List.getElem_mem hi)
  rw [clause_product_top b.1 b.2.1 hl len w]
  have eq : indexMask n [es[i].1.index,es[i].2.index,l.index]=edgeKey n es[i] := triple_incident inc
  rw [eq]
  have ne : edgeKey n es[i]≠s := by
    intro e
    have q := pair_mask_weight b.1 b.2.1 b.2.2
    change weight (edgeKey n es[i])=2 at q
    rw [e,w] at q
    contradiction
  exact beq_eq_false_iff_ne.mpr ne

theorem nonincident_high_nonzero {n : Nat} {es : List Edge} {l : Literal} (h : SimpleEdges n es)
    (hl : l.index<n) {i : Nat} (hi : i<es.length)
    (out : es[i].1.index≠l.index ∧ es[i].2.index≠l.index) :
    (highMatrix n 2 (edgeRows n es) l)[i]'(by simpa [high_edge_length] using hi)≠
      List.replicate (highBasis n 2).length false := by
  intro zero
  obtain ⟨j,hj,col⟩ := private_edge_column h hl hi out
  have il : i<(highMatrix n 2 (edgeRows n es) l).length := by simpa [high_edge_length] using hi
  have v := congrArg (fun w : Bits => value w i) col
  rw [get_map_value _ _ il,zero,value_zero,variable_mask_value _ _ _ hi] at v
  simp at v

theorem edge_overflow_private {n : Nat} {es : List Edge} {l : Literal}
    (h : SimpleEdges n es) (hl : l.index<n) :
    PrivateOverflow (highBasis n 2).length (highMatrix n 2 (edgeRows n es) l) := by
  intro i hi nz
  have ie : i<es.length := by simpa [high_edge_length] using hi
  have out : es[i].1.index≠l.index ∧ es[i].2.index≠l.index := by
    constructor
    · intro e
      exact nz (incident_high_zero h hl ie (Or.inl e))
    · intro e
      exact nz (incident_high_zero h hl ie (Or.inr e))
  obtain ⟨j,hj,col⟩ := private_edge_column h hl ie out
  exact ⟨j,hj,by simpa [high_edge_length] using col⟩

theorem retained_edge_product {n : Nat} {es : List Edge} {l : Literal}
    (h : SimpleEdges n es) (hl : l.index<n) (i : Nat)
    (hi : i<(highMatrix n 2 (edgeRows n es) l).length)
    (zero : (highMatrix n 2 (edgeRows n es) l)[i]=List.replicate (highBasis n 2).length false)
    (hj : i<(lowMatrix n 2 (edgeRows n es) l).length) :
    Span (basis n 2).length (vectors n 2 (edgeRows n es)) (lowMatrix n 2 (edgeRows n es) l)[i] := by
  have ie : i<es.length := by simpa [high_edge_length] using hi
  have inc : es[i].1.index=l.index ∨ es[i].2.index=l.index := by
    by_cases e : es[i].1.index=l.index
    · exact Or.inl e
    · by_cases r : es[i].2.index=l.index
      · exact Or.inr r
      · exact False.elim (nonincident_high_nonzero h hl ie ⟨e,r⟩ zero)
  let p := reduce (clauseFalse n [es[i].1,es[i].2])
  have b := h.1 es[i] (List.getElem_mem ie)
  have fit : Fits n p := fits_reduce (fits_clause_false _ _)
  let q := product n p l
  have qfit : Fits n q := fits_reduce (fits_mul fit (fits_literal _ _))
  have eq := incident_product b.1 b.2.1 hl inc
  rw [low_edge_row n es l i ie,←reduce_coefficients (low_len n 2) (fits_mul fit (fits_literal _ _))]
  change InSpan n 2 (edgeRows n es) q
  by_cases same : (es[i].1.index=l.index ∧ es[i].1.positive=l.positive) ∨
                   (es[i].2.index=l.index ∧ es[i].2.positive=l.positive)
  · simp only [same,ite_true] at eq
    apply (in_span_equiv qfit fit eq).mpr
    exact generator_in_span (List.mem_map.mpr ⟨es[i],List.getElem_mem ie,rfl⟩)
  · simp only [same,ite_false] at eq
    apply (in_span_equiv qfit (by simp [Fits] : Fits n []) eq).mpr
    unfold InSpan
    rw [coeff_nil]
    exact span_zero _ _

theorem simple_edges_fixed {n : Nat} {es : List Edge} (h : SimpleEdges n es) :
    round n 2 (edgeRows n es)=edgeRows n es :=
  private_fixed (edge_rows_cap h) (fun _l hl => edge_overflow_private h (literal_index hl))
    (fun _l hl => retained_edge_product h (literal_index hl))

theorem pair_scope (a b : Literal) : (InterfaceTable.clauseScope [a,b]).length≤2 := by
  have nd := PvsNP.CutRank.nodup_unique ([a,b].map Literal.index)
  have inc : ([a,b].map Literal.index).eraseDups ⊆ [a,b].map Literal.index :=
    fun x hx => List.mem_eraseDups.mp hx
  simpa [InterfaceTable.clauseScope] using nd.length_le_of_subset inc

theorem initial_edges (n : Nat) (es : List Edge) :
    initial n 2 (edgesCNF es)=edgeRows n es := by
  unfold initial edgesCNF edgeRows
  rw [List.filter_map,List.map_map]
  have e : es.filter ((fun c => decide ((InterfaceTable.clauseScope c).length≤2)) ∘ fun e => [e.1,e.2])=es := by
    apply List.filter_eq_self.mpr
    intro e _
    exact decide_eq_true (pair_scope e.1 e.2)
  rw [e]
  rfl

theorem simple_edges_no_degree_two {n : Nat} {es : List Edge} (h : SimpleEdges n es) :
    ¬ ∃ ss,Calculus.verify n 2 (edgesCNF es) ss=true :=
  fixed_barrier (edges_independent h) (simple_edges_fixed h)
    (fun p hp => generator_in_span (by rwa [initial_edges] at hp)) (constant_not_edge_span h)

theorem simple_edges_detect_false {n : Nat} {es : List Edge} (h : SimpleEdges n es) :
    detect n 2 (edgesCNF es)=false := by
  cases e : detect n 2 (edgesCNF es)
  · rfl
  · obtain ⟨ss,proof⟩ := export_complete e
    exact False.elim (simple_edges_no_degree_two h ⟨ss,export_verified proof⟩)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
