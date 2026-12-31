import PvsNP.AffineFourierSemanticSolve

/-! Normalization cannot add literals: every emitted clause consists
of a basis whose rank is bounded by the input equation count. The
sum bound also accounts for event dominance and constant folding. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem normalized_basis_le {n : Nat} {rs : System} {s : Space}
    (hr : Bounded n rs) (e : normalizeSpace n rs=some s) :
    s.basis.length≤rs.length := by
  obtain ⟨hs,eq,dim⟩ := normalize_space_valid hr e
  let p := Frontier.fullSpace n
  have hp := Frontier.full_space_valid n
  obtain ⟨a,len,m⟩ := valid_has_model hs
  have mp : Model p.basis a := by intro r h; contradiction
  obtain ⟨t,et,mt⟩ := intersect_model_exact hp hr len mp ((eq a len).mp m)
  have ht := intersect_valid hp hr et
  have same : Equiv n t.basis s.basis := by
    intro w wl
    rw [intersection_model hp hr et w wl,eq w wl]
    constructor
    · exact And.right
    · intro h
      exact ⟨by intro r h; contradiction,h⟩
  have key := (canonical_iff ht.1 hs.1).mpr same
  rw [ht.2,hs.2] at key
  have free := congrArg Key.free (Option.some.inj key)
  have rk := reject_rows_codim hp hr et
  have full : p.key.free=n := Frontier.free_plan_count n
  rw [free,full] at rk
  have sameLen : s.basis.length=(rejectRows n p rs).length := by
    change s.basis.length=(rejectRows n (Frontier.fullSpace n) rs).length
    omega
  rw [sameLen]
  exact reject_rows_length n p rs

theorem make_event_basis_le {n : Nat} {c : List FormLiteral} {e : Event}
    (hc : ∀ l∈c,l.1.1.length≤n) (h : makeEvent n c=some e) :
    e.space.basis.length≤c.length := by
  unfold makeEvent at h
  cases en : normalizeSpace n (falseRows c) with
  | none => simp [en] at h
  | some s =>
    simp only [en,Option.map_some,Option.some.injEq] at h
    subst e
    simpa [falseRows] using normalized_basis_le (false_rows_bounded hc) en

def eventDegree (es : List Event) : Nat := (es.map fun e => e.space.basis.length).sum

theorem event_degree_filter (es : List Event) (p : Event → Bool) :
    eventDegree (es.filter p)≤eventDegree es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases h : p e <;> simp [eventDegree,h,eventDegree] at ih ⊢ <;> omega

theorem insert_event_degree (e : Event) (es : List Event) :
    eventDegree (insertEvent e es)≤e.space.basis.length+eventDegree es := by
  unfold insertEvent
  split
  · omega
  · change e.space.basis.length+eventDegree (es.filter _)≤_
    exact Nat.add_le_add_left (event_degree_filter es _) _

theorem maximal_event_degree {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    eventDegree (maximalEvents n f)≤degree f := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c f ih =>
    have h := ih (fun d hd l hl => hf d (by simp [hd]) l hl)
    simp only [maximalEvents]
    cases e : makeEvent n c with
    | none =>
      change eventDegree (maximalEvents n f)≤c.length+degree f
      omega
    | some t =>
      have a := insert_event_degree t (maximalEvents n f)
      have b := make_event_basis_le (fun l hl => hf c (by simp) l hl) e
      change eventDegree (insertEvent t (maximalEvents n f))≤c.length+degree f
      omega

theorem fold_formula_degree (f : FormCNF) : degree (foldFormula f)≤degree f := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c f ih =>
    unfold foldFormula
    rw [List.filterMap_cons]
    cases e : foldClause c with
    | none =>
      change degree (foldFormula f)≤c.length+degree f
      omega
    | some d =>
      change d.length+degree (foldFormula f)≤c.length+degree f
      have h := (fold_clause_sub e).length_le
      omega

theorem reduced_formula_degree {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    degree (reducedFormula n f)≤degree f := by
  have h := maximal_event_degree (fold_formula_bounded hf)
  have q := fold_formula_degree f
  have e : degree (reducedFormula n f)=eventDegree (maximalEvents n (foldFormula f)) := by
    simp [degree,reducedFormula,Union.clauses,Union.events,eventDegree,Union.eventClause,
      List.map_map,Function.comp_def]
  omega

end PvsNP.CNF.Affine.Fourier
