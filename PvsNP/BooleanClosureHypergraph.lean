import PvsNP.BooleanClosureHyperedgePolys

/-! Uniform simple hypergraphs give a degree-d barrier. The d
variables in each clause are distinct and no two clauses use the
same set. Each clause's top coordinate is private; multiplying by
a nonincident variable gives a private degree-(d+1) coordinate.
All legal incident products remain in the original row space. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open Affine (dot)

def hyperKey (n : Nat) (c : Clause) : Bits := indexMask n (c.map Literal.index)
def hyperAug (n : Nat) (l : Literal) (c : Clause) : Bits := indexMask n (l.index::c.map Literal.index)
def hyperRows (n : Nat) (f : Formula) : List Poly := f.map fun c => reduce (clauseFalse n c)

def UniformSimple (n d : Nat) (f : Formula) : Prop :=
  (∀ c∈f,c.length=d ∧ (c.map Literal.index).Nodup ∧ ∀ l∈c,l.index<n) ∧
    (f.map (hyperKey n)).Nodup

theorem hyper_weight {n d : Nat} {f : Formula} (h : UniformSimple n d f) {c : Clause} (hc : c∈f) :
    weight (hyperKey n c)=d := by
  have b := h.1 c hc
  have fit : ∀ i∈c.map Literal.index,i<n := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
    exact b.2.2 l hl
  unfold hyperKey
  rw [index_mask_weight b.2.1 fit,List.length_map,b.1]

theorem hyper_cap {n d : Nat} {f : Formula} (h : UniformSimple n d f) :
    ∀ p∈hyperRows n f,degreeOK n d p=true := by
  intro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  have b := h.1 c hc
  exact cap_reduce (clause_degree b.2.2 (Nat.le_of_eq b.1))

theorem hyper_key_inj {n d : Nat} {f : Formula} (h : UniformSimple n d f)
    {i j : Nat} (hi : i<f.length) (hj : j<f.length) :
    hyperKey n f[i]=hyperKey n f[j] ↔ i=j := by
  have li : i<(f.map (hyperKey n)).length := by simpa using hi
  have lj : j<(f.map (hyperKey n)).length := by simpa using hj
  simpa only [List.getElem_map] using (h.2.getElem_inj (hi := li) (hj := lj))

theorem hyper_column {n d : Nat} {f : Formula} (h : UniformSimple n d f) {i : Nat} (hi : i<f.length) :
    ∃ (j : Nat) (hj : j<(basis n d).length), (basis n d)[j]=hyperKey n f[i] ∧
      (vectors n d (hyperRows n f)).map (value · j)=variableMask f.length i := by
  have len : (hyperKey n f[i]).length=n := index_mask_length _ _
  have wt := hyper_weight h (List.getElem_mem hi)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem_basis n d _).mpr ⟨len,by omega⟩)
  refine ⟨j,hj,eq,?_⟩
  unfold vectors
  rw [coeff_column _ _ hj,hyperRows,List.map_map]
  apply value_ext (by simp [variable_mask_length])
  intro k
  by_cases hk : k<f.length
  · rw [get_map_value _ _ hk,variable_mask_value _ _ _ hk]
    have b := h.1 f[k] (List.getElem_mem hk)
    change odd (coefficient (basis n d)[j] (reduce (clauseFalse n f[k])))=_
    rw [eq,clause_uniform_top b.2.2 len (wt.trans b.1.symm)]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    exact (hyper_key_inj h hk hi).trans eq_comm
  · have out : (f.map ((fun p => odd (coefficient (basis n d)[j] p)) ∘
        fun c => reduce (clauseFalse n c))).length≤k := by simp; omega
    have out' : (variableMask f.length i).length≤k := by rw [variable_mask_length]; omega
    simp [value,List.getElem?_eq_none out,List.getElem?_eq_none out']

theorem hyper_independent {n d : Nat} {f : Formula} (h : UniformSimple n d f) :
    BasisOK n d (hyperRows n f) := by
  refine ⟨hyper_cap h,?_⟩
  intro w wl zero
  have len : w.length=f.length := by simpa [vectors,hyperRows] using wl
  apply value_ext (by simp [wl])
  intro i
  rw [value_zero]
  by_cases hi : i<f.length
  · obtain ⟨j,hj,eq,col⟩ := hyper_column h hi
    have q := congrArg (fun a : Bits => value a j) zero
    rw [sum_value,value_zero,col,dot_variable_mask _ _ _ len hi] at q
    exact q
  · have le : w.length≤i := by omega
    simp [value,List.getElem?_eq_none le]

theorem hyper_no_constant {n d : Nat} {f : Formula} (h : UniformSimple n d f) (pos : 0<d) :
    ¬ InSpan n d (hyperRows n f) (constant n 1) := by
  rintro ⟨w,wl,eq⟩
  have len : w.length=f.length := by simpa [vectors,hyperRows] using wl
  have wz : w=List.replicate f.length false := by
    apply value_ext (by simp [len])
    intro i
    rw [value_zero]
    by_cases hi : i<f.length
    · obtain ⟨j,hj,key,col⟩ := hyper_column h hi
      have q := congrArg (fun a : Bits => value a j) eq
      rw [sum_value,col,dot_variable_mask _ _ _ len hi] at q
      have wt := hyper_weight h (List.getElem_mem hi)
      have ne : List.replicate n false≠hyperKey n f[i] := by
        intro e
        rw [←e,weight_zero] at wt
        omega
      have rhs : value (coefficients (basis n d) (constant n 1)) j=false := by
        rw [coefficients,get_map_value _ _ hj,key]
        simp [constant,coefficient,ne,odd_zero]
      exact q.trans rhs
    · have le : w.length≤i := by omega
      simp [value,List.getElem?_eq_none le]
  rw [wz,sum_zero] at eq
  have c : coefficients (basis n d) (constant n 1)=List.replicate (basis n d).length false := eq.symm
  have a := List.map_eq_replicate_iff.mp c (List.replicate n false) (zero_mem n d)
  simp [constant,coefficient,odd_one] at a

theorem incident_aug {n : Nat} {c : Clause} {l : Literal}
    (inc : l.index∈c.map Literal.index) : hyperAug n l c=hyperKey n c := by
  apply index_mask_congr
  intro i _
  simp
  intro e
  simpa [e] using inc

theorem outside_aug_weight {n d : Nat} {f : Formula} (h : UniformSimple n d f)
    {c : Clause} (hc : c∈f) {l : Literal} (hl : l.index<n) (out : l.index∉c.map Literal.index) :
    weight (hyperAug n l c)=d+1 := by
  have b := h.1 c hc
  unfold hyperAug
  rw [index_mask_weight (List.nodup_cons.mpr ⟨out,b.2.1⟩)]
  · simp [b.1]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hl
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact b.2.2 x hx

theorem outside_aug_cancel {n : Nat} {c c' : Clause} {l : Literal}
    (h : l.index∉c.map Literal.index) (h' : l.index∉c'.map Literal.index)
    (eq : hyperAug n l c=hyperAug n l c') : hyperKey n c=hyperKey n c' := by
  apply index_mask_congr
  intro i hi
  have q := index_mask_mem_eq eq hi
  by_cases e : i=l.index
  · subst i
    simp [h,h']
  · simpa [e] using q

theorem hyper_high_column {n d : Nat} {f : Formula} {l : Literal} (h : UniformSimple n d f)
    (hl : l.index<n) {j : Nat} (hj : j<(highBasis n d).length) :
    (highMatrix n d (hyperRows n f) l).map (value · j)=
      f.map (fun c => hyperAug n l c==(highBasis n d)[j]) := by
  unfold highMatrix
  rw [coeff_column _ _ hj]
  unfold products hyperRows
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro c hc
  have b := h.1 c hc
  obtain ⟨len,w⟩ := (high_basis_mem n d _).mp (List.getElem_mem hj)
  exact uniform_product_top b.2.2 hl len (by omega)

theorem hyper_private_column {n d : Nat} {f : Formula} {l : Literal} (h : UniformSimple n d f)
    (hl : l.index<n) {i : Nat} (hi : i<f.length)
    (outside : l.index∉f[i].map Literal.index) :
    ∃ (j : Nat) (_hj : j<(highBasis n d).length),
      (highMatrix n d (hyperRows n f) l).map (value · j)=variableMask f.length i := by
  have len : (hyperAug n l f[i]).length=n := index_mask_length _ _
  have w := outside_aug_weight h (List.getElem_mem hi) hl outside
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((high_basis_mem n d _).mpr ⟨len,w⟩)
  refine ⟨j,hj,?_⟩
  rw [hyper_high_column h hl hj,eq]
  apply value_ext (by simp [variable_mask_length])
  intro k
  by_cases hk : k<f.length
  · rw [get_map_value _ _ hk,variable_mask_value _ _ _ hk]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    constructor
    · intro e
      have out : l.index∉f[k].map Literal.index := by
        intro inc
        have er := incident_aug (n := n) inc
        rw [er] at e
        have wt := hyper_weight h (List.getElem_mem hk)
        rw [e,w] at wt
        omega
      exact ((hyper_key_inj h hk hi).mp (outside_aug_cancel out outside e)).symm
    · rintro rfl
      rfl
  · have out : (f.map (fun c => hyperAug n l c==hyperAug n l f[i])).length≤k := by simp; omega
    have out' : (variableMask f.length i).length≤k := by rw [variable_mask_length]; omega
    simp [value,List.getElem?_eq_none out,List.getElem?_eq_none out']

theorem high_hyper_length (n d : Nat) (f : Formula) (l : Literal) :
    (highMatrix n d (hyperRows n f) l).length=f.length := by simp [highMatrix,products,hyperRows]

theorem low_hyper_length (n d : Nat) (f : Formula) (l : Literal) :
    (lowMatrix n d (hyperRows n f) l).length=f.length := by simp [lowMatrix,products,hyperRows]

theorem high_hyper_row (n d : Nat) (f : Formula) (l : Literal) (i : Nat) (hi : i<f.length) :
    (highMatrix n d (hyperRows n f) l)[i]'(by simpa [high_hyper_length] using hi)=
      coefficients (highBasis n d) (mul (reduce (clauseFalse n f[i])) (literalFalse n l)) := by
  simp [highMatrix,products,hyperRows]

theorem low_hyper_row (n d : Nat) (f : Formula) (l : Literal) (i : Nat) (hi : i<f.length) :
    (lowMatrix n d (hyperRows n f) l)[i]'(by simpa [low_hyper_length] using hi)=
      coefficients (basis n d) (mul (reduce (clauseFalse n f[i])) (literalFalse n l)) := by
  simp [lowMatrix,products,hyperRows]

theorem hyper_incident_zero {n d : Nat} {f : Formula} {l : Literal} (h : UniformSimple n d f)
    (hl : l.index<n) {i : Nat} (hi : i<f.length)
    (inc : l.index∈f[i].map Literal.index) :
    (highMatrix n d (hyperRows n f) l)[i]'(by simpa [high_hyper_length] using hi)=
      List.replicate (highBasis n d).length false := by
  rw [high_hyper_row n d f l i hi]
  apply List.map_eq_replicate_iff.mpr
  intro s hs
  obtain ⟨len,w⟩ := (high_basis_mem n d s).mp hs
  have b := h.1 f[i] (List.getElem_mem hi)
  rw [uniform_product_top b.2.2 hl len (by omega)]
  have ne : hyperAug n l f[i]≠s := by
    intro eq
    rw [incident_aug inc] at eq
    have ht := hyper_weight h (List.getElem_mem hi)
    rw [eq,w] at ht
    omega
  exact beq_eq_false_iff_ne.mpr ne

theorem hyper_nonincident_nonzero {n d : Nat} {f : Formula} {l : Literal} (h : UniformSimple n d f)
    (hl : l.index<n) {i : Nat} (hi : i<f.length)
    (out : l.index∉f[i].map Literal.index) :
    (highMatrix n d (hyperRows n f) l)[i]'(by simpa [high_hyper_length] using hi)≠
      List.replicate (highBasis n d).length false := by
  intro zero
  obtain ⟨j,hj,col⟩ := hyper_private_column h hl hi out
  have il : i<(highMatrix n d (hyperRows n f) l).length := by simpa [high_hyper_length] using hi
  have v := congrArg (fun w : Bits => value w i) col
  rw [get_map_value _ _ il,zero,value_zero,variable_mask_value _ _ _ hi] at v
  simp at v

theorem hyper_private {n d : Nat} {f : Formula} {l : Literal}
    (h : UniformSimple n d f) (hl : l.index<n) :
    PrivateOverflow (highBasis n d).length (highMatrix n d (hyperRows n f) l) := by
  intro i hi nz
  have ie : i<f.length := by simpa [high_hyper_length] using hi
  have out : l.index∉f[i].map Literal.index := fun inc => nz (hyper_incident_zero h hl ie inc)
  obtain ⟨j,hj,col⟩ := hyper_private_column h hl ie out
  exact ⟨j,hj,by simpa [high_hyper_length] using col⟩

theorem hyper_retained {n d : Nat} {f : Formula} {l : Literal}
    (h : UniformSimple n d f) (hl : l.index<n) (i : Nat)
    (hi : i<(highMatrix n d (hyperRows n f) l).length)
    (zero : (highMatrix n d (hyperRows n f) l)[i]=List.replicate (highBasis n d).length false)
    (hj : i<(lowMatrix n d (hyperRows n f) l).length) :
    Span (basis n d).length (vectors n d (hyperRows n f)) (lowMatrix n d (hyperRows n f) l)[i] := by
  have ie : i<f.length := by simpa [high_hyper_length] using hi
  have inc : l.index∈f[i].map Literal.index := by
    apply Classical.byContradiction
    intro out
    exact hyper_nonincident_nonzero h hl ie out zero
  obtain ⟨a,ha,ai⟩ := List.mem_map.mp inc
  let p := reduce (clauseFalse n f[i])
  have b := h.1 f[i] (List.getElem_mem ie)
  have fit : Fits n p := fits_reduce (fits_clause_false _ _)
  let q := product n p l
  have qfit : Fits n q := fits_reduce (fits_mul fit (fits_literal _ _))
  have eq := uniform_incident_product b.2.2 hl ha ai
  rw [low_hyper_row n d f l i ie,←reduce_coefficients (low_len n d) (fits_mul fit (fits_literal _ _))]
  change InSpan n d (hyperRows n f) q
  by_cases same : a.positive=l.positive
  · simp only [same,ite_true] at eq
    apply (in_span_equiv qfit fit eq).mpr
    exact generator_in_span (List.mem_map.mpr ⟨f[i],List.getElem_mem ie,rfl⟩)
  · simp only [same,ite_false] at eq
    apply (in_span_equiv qfit (by simp [Fits] : Fits n []) eq).mpr
    unfold InSpan
    rw [coeff_nil]
    exact span_zero _ _

theorem uniform_simple_fixed {n d : Nat} {f : Formula} (h : UniformSimple n d f) :
    round n d (hyperRows n f)=hyperRows n f :=
  private_fixed (hyper_cap h) (fun _l hl => hyper_private h (literal_index hl))
    (fun _l hl => hyper_retained h (literal_index hl))

theorem uniform_initial {n d : Nat} {f : Formula} (h : UniformSimple n d f) :
    initial n d f=hyperRows n f := by
  unfold initial hyperRows
  have e : (f.filter fun c => (InterfaceTable.clauseScope c).length≤d)=f := by
    apply List.filter_eq_self.mpr
    intro c hc
    have b := h.1 c hc
    have nd := PvsNP.CutRank.nodup_unique (c.map Literal.index)
    have inc : (c.map Literal.index).eraseDups⊆c.map Literal.index := fun x hx => List.mem_eraseDups.mp hx
    have len := nd.length_le_of_subset inc
    simp [InterfaceTable.clauseScope] at len ⊢
    have eq := b.1
    exact decide_eq_true (Nat.le_trans len (Nat.le_of_eq eq))
  rw [e]

theorem uniform_simple_no_refutation {n d : Nat} {f : Formula} (h : UniformSimple n d f) (pos : 0<d) :
    ¬ ∃ ss,Calculus.verify n d f ss=true :=
  fixed_barrier (hyper_independent h) (uniform_simple_fixed h)
    (fun p hp => generator_in_span (by rwa [uniform_initial h] at hp)) (hyper_no_constant h pos)

theorem uniform_simple_detect_false {n d : Nat} {f : Formula} (h : UniformSimple n d f) (pos : 0<d) :
    detect n d f=false := by
  cases e : detect n d f
  · rfl
  · obtain ⟨ss,proof⟩ := export_complete e
    exact False.elim (uniform_simple_no_refutation h pos ⟨ss,export_verified proof⟩)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
