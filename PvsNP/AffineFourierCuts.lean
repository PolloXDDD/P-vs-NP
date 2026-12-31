import PvsNP.AffineFourierBoundary

/-! The actual projected frontier at a cut is contained in the
intersection of the two frequency spaces. Its cardinality is bounded
by the Gaussian dimension of that intersection. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly Unique)

def advance (n : Nat) (after : FormCNF) : FormCNF → Poly → Poly
  | [],p => p
  | c::cs,p => advance n after cs (projectedStep n c (cs++after) p)

def startState (n : Nat) (rs : System) (f : FormCNF) : Poly :=
  prune (keep (suffixKernel n f)) (rowProduct n rs)

def cutState (n : Nat) (rs : System) (before after : FormCNF) : Poly :=
  advance n after before (startState n rs (before++after))

theorem support_prune {Q : Bits → Prop} {p : Poly} {b : Bits → Bool}
    (h : Supported Q p) : Supported Q (prune b p) :=
  fun t ht => h t (List.mem_filter.mp ht).1

theorem prune_kept (b : Bits → Bool) (p : Poly) :
    Supported (fun s => b s=true) (prune b p) :=
  fun _t ht => (List.mem_filter.mp ht).2

theorem unique_prune {p : Poly} {b : Bits → Bool} (h : Unique p) :
    Unique (prune b p) := List.Pairwise.filter _ h

theorem unique_mul (p q : Poly) : Unique (mul p q) := BooleanPolynomial.normalize_unique _

theorem unique_row_product (n : Nat) (rs : System) : Unique (rowProduct n rs) := by
  cases rs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons r rs => exact unique_mul _ _

theorem advance_valid {n : Nat} {after before : FormCNF} {p : Poly}
    (h : FormBounded n before) (hp : BooleanPolynomial.Fits n p) (hu : Unique p) :
    BooleanPolynomial.Fits n (advance n after before p) ∧ Unique (advance n after before p) := by
  induction before generalizing p with
  | nil => exact ⟨hp,hu⟩
  | cons c cs ih =>
    have hc : ∀ l∈c,l.1.1.length≤n := fun l hl => h c (by simp) l hl
    have ht : FormBounded n cs := fun d hd l hl => h d (by simp [hd]) l hl
    exact ih ht (prune_fits (fits_mul hp (clause_numerator_fits hc))) (unique_prune (unique_mul _ _))

theorem advance_kept {n : Nat} {after before : FormCNF} {p : Poly}
    (h : Supported (fun s => keep (suffixKernel n (before++after)) s=true) p) :
    Supported (fun s => keep (suffixKernel n after) s=true) (advance n after before p) := by
  induction before generalizing p with
  | nil => exact h
  | cons c cs ih => exact ih (prune_kept _ _)

theorem clause_annihilates {n : Nat} {c : List FormLiteral} {a : Bits}
    (h : ∀ l∈c,dot l.1.1 a=false) :
    Supported (fun s => dot s a=false) (clauseNumerator n c) := by
  unfold clauseNumerator
  apply support_normalize
  apply support_sub (support_constant (Q:=fun s => dot s a=false) (zero_replicate_dot n a) _)
  apply row_product_support
  intro r hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  exact h l hl

theorem advance_annihilates {n : Nat} {before after : FormCNF} {p : Poly} {a : Bits}
    (hs : Supported (fun s => dot s a=false) p)
    (h : ∀ c∈before,∀ l∈c,dot l.1.1 a=false) :
    Supported (fun s => dot s a=false) (advance n after before p) := by
  induction before generalizing p with
  | nil => exact hs
  | cons c cs ih =>
    exact ih (support_prune (support_mul (xor_kernel a) hs
      (clause_annihilates (fun l hl => h c (by simp) l hl))))
      (fun d hd l hl => h d (by simp [hd]) l hl)

def prefixRows (rs : System) (before : FormCNF) : System :=
  (rs.map fun r => (r.1,false))++homogeneous before

theorem prefix_bounded {n : Nat} {rs : System} {before : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) : Bounded n (prefixRows rs before) := by
  apply bounded_append _ (homogeneous_bounded hb)
  intro r hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hr u hu

theorem prefix_annihilates {n : Nat} {rs : System} {before after : FormCNF} {a : Bits}
    (h : Model (prefixRows rs before) a) :
    Supported (fun s => dot s a=false) (cutState n rs before after) := by
  apply advance_annihilates
  · apply support_prune
    apply row_product_support
    intro r hr
    exact h (r.1,false) (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · exact homogeneous_model (fun r hr => h r (List.mem_append_right _ hr))

def prefixKernel (n : Nat) (rs : System) (before : FormCNF) : Option Space :=
  normalizeSpace n (prefixRows rs before)

theorem prefix_exists {n : Nat} {rs : System} {before : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) :
    ∃ p,prefixKernel n rs before=some p ∧ p.Valid n ∧ Equiv n p.basis (prefixRows rs before) := by
  have h := prefix_bounded hr hb
  cases e : prefixKernel n rs before with
  | none =>
    have m : Model (prefixRows rs before) (List.replicate n false) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
        exact dot_right_zero _ _
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
        exact dot_right_zero _ _
    exact False.elim ((normalize_space_none h e _ (by simp)) m)
  | some p =>
    obtain ⟨hv,eq,_⟩ := normalize_space_valid h e
    exact ⟨p,rfl,hv,eq⟩

theorem suffix_exists {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    ∃ s,suffixKernel n f=some s ∧ s.Valid n ∧ Equiv n s.basis (homogeneous f) := by
  obtain ⟨p,e,h,eq⟩ := prefix_exists (rs:=[]) (by intro r hr; contradiction) hf
  exact ⟨p,e,h,eq⟩

def cutBoundary (n : Nat) (rs : System) (before after : FormCNF) : Option Space := do
  let p ← prefixKernel n rs before
  let q ← suffixKernel n after
  boundarySpace n p q

theorem cut_inputs {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after) :
    ∃ b,cutBoundary n rs before after=some b ∧ b.Valid n ∧
      (cutState n rs before after).length≤2^b.key.free := by
  obtain ⟨p,ep,hp,eqp⟩ := prefix_exists hr hb
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists ha
  obtain ⟨b,eb,hb',_⟩ := boundary_exists hp hq
  refine ⟨b,by simp [cutBoundary,ep,eq,eb],hb',?_⟩
  have hs : BooleanPolynomial.Fits n (startState n rs (before++after)) := prune_fits (row_product_fits hr)
  have hu : Unique (startState n rs (before++after)) := unique_prune (unique_row_product n rs)
  obtain ⟨fit,uniq⟩ := advance_valid (after:=after) hb hs hu
  apply boundary_length hp hq eb fit uniq
  intro t ht
  constructor
  · apply (implied_row_iff hp).mpr
    intro a len m
    exact prefix_annihilates ((eqp a len).mp m) t ht
  · have h := advance_kept (before:=before) (after:=after)
      (prune_kept (keep (suffixKernel n (before++after))) (rowProduct n rs)) t ht
    rw [eq] at h
    exact h

def cutRank (n : Nat) (rs : System) (before after : FormCNF) : Nat :=
  match cutBoundary n rs before after with
  | none => n
  | some b => b.key.free

theorem cut_rank_bound {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after) :
    (cutState n rs before after).length≤2^cutRank n rs before after := by
  obtain ⟨b,e,_,le⟩ := cut_inputs hr hb ha
  simpa [cutRank,e] using le


theorem trace_cut (n : Nat) (before after : FormCNF) (p : Poly) :
    (trace n (before++after) p)[before.length]?=some (advance n after before p) := by
  induction before generalizing p with
  | nil => cases after <;> rfl
  | cons c cs ih =>
    change (trace n (cs++after) (projectedStep n c (cs++after) p))[cs.length]?=_
    exact ih _

theorem input_trace_cut (n : Nat) (rs : System) (before after : FormCNF) :
    (trace n (before++after) (startState n rs (before++after)))[before.length]?=
      some (cutState n rs before after) := trace_cut n before after _

theorem input_trace_rank {n : Nat} {rs : System} {before after : FormCNF} {p : Poly}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after)
    (e : (trace n (before++after) (startState n rs (before++after)))[before.length]?=some p) :
    p.length≤2^cutRank n rs before after := by
  rw [input_trace_cut] at e
  cases e
  exact cut_rank_bound hr hb ha


theorem cut_rank_le {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after) :
    cutRank n rs before after≤n := by
  obtain ⟨b,e,hb',_⟩ := cut_inputs hr hb ha
  have le : (models n b).length≤(ParityProjection.words n).length :=
    List.length_filter_le _ _
  rw [models_length hb',ParityProjection.words_length] at le
  unfold cutRank
  rw [e]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le

end PvsNP.CNF.Affine.Fourier
