import PvsNP.BooleanClosureTraceSpec

/-! The proof-producing closure follows the same independent
row insertions and saturation rounds as the decision-only closure.
Consequently a positive detector result has an exported, independently
checked numbered certificate. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem extend_append (n d : Nat) (ps xs ys : List Poly) :
    extend n d ps (xs++ys)=extend n d (extend n d ps xs) ys := by
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih => exact ih (insert n d ps x)

theorem derive_masks_spec {n d : Nat} {f : Formula} {t : Trace} {es : List Entry} {l : Literal}
    (h : t.Valid n d f) (valid : ValidRefs n d t.rows es) (hl : l.index<n)
    (ws : List Bits) (legal : ∀ w∈ws,degreeOK n d (product n (combo w (es.map Prod.snd)) l)=true) :
    ∃ u,deriveMasks n d f es l ws t=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=extend n d t.polys (ws.map fun w => product n (combo w (es.map Prod.snd)) l) := by
  induction ws generalizing t with
  | nil => exact ⟨t,rfl,h,t.extends_refl,rfl⟩
  | cons w ws ih =>
    obtain ⟨v,run,vh,ext,eq⟩ := derive_mask_spec h valid hl w (legal w (by simp))
    obtain ⟨u,run',uh,ext',eq'⟩ := ih vh (Trace.valid_extend_refs ext valid)
      (fun w hw => legal w (by simp [hw]))
    exact ⟨u,by simp [deriveMasks,run,run'],uh,Trace.extends_trans ext ext',
      by simp [extend,eq',eq]⟩

theorem derive_literals_spec {n d : Nat} {f : Formula} {t : Trace} {es : List Entry}
    (h : t.Valid n d f) (valid : ValidRefs n d t.rows es)
    (ls : List Literal) (bounds : ∀ l∈ls,l.index<n) :
    ∃ u,deriveLiterals n d f es ls t=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=extend n d t.polys (ls.flatMap (consequences n d (es.map Prod.snd))) := by
  induction ls generalizing t with
  | nil => exact ⟨t,rfl,h,t.extends_refl,rfl⟩
  | cons l ls ih =>
    have cap : ∀ p∈es.map Prod.snd,degreeOK n d p=true := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      exact (valid e he).choose_spec.2.2.1
    have legal (w : Bits) (hw : w∈legalMasks n d (es.map Prod.snd) l) :
        degreeOK n d (product n (combo w (es.map Prod.snd)) l)=true :=
      (legal_iff cap w).mp (mask_zero (high_width n d (es.map Prod.snd) l) hw).2
    obtain ⟨v,run,vh,ext,eq⟩ := derive_masks_spec h valid (bounds l (by simp)) _ legal
    obtain ⟨u,run',uh,ext',eq'⟩ := ih vh (Trace.valid_extend_refs ext valid)
      (fun l hl => bounds l (by simp [hl]))
    refine ⟨u,by simp [deriveLiterals,run,run'],uh,Trace.extends_trans ext ext',?_⟩
    change u.polys=extend n d t.polys
      (consequences n d (es.map Prod.snd) l++ls.flatMap (consequences n d (es.map Prod.snd)))
    rw [extend_append,eq']
    rw [eq]
    rfl

theorem trace_round_spec {n d : Nat} {f : Formula} {t : Trace} (h : t.Valid n d f) :
    ∃ u,traceRound n d f t=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=round n d t.polys :=
  derive_literals_spec h h.2 _ (fun _ hl => literal_index hl)

theorem trace_saturate_spec {n d : Nat} {f : Formula} {t : Trace} (h : t.Valid n d f)
    (k : Nat) : ∃ u,traceSaturate n d f k t=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=saturate n d k t.polys := by
  induction k generalizing t with
  | zero => exact ⟨t,rfl,h,t.extends_refl,rfl⟩
  | succ k ih =>
    obtain ⟨v,run,vh,ext,eq⟩ := trace_round_spec h
    have lengths : v.entries.length=(round n d t.polys).length := by
      simpa [Trace.polys] using congrArg List.length eq
    by_cases same : (round n d t.polys).length=t.polys.length
    · have same' : t.entries.length=v.entries.length := by
        rw [lengths,same]; simp [Trace.polys]
      exact ⟨t,by simp [traceSaturate,run,same'],h,t.extends_refl,by simp [saturate,same]⟩
    · have ne : t.entries.length≠v.entries.length := by
        intro e
        apply same
        rw [←lengths,←e]
        simp [Trace.polys]
      obtain ⟨u,run',uh,ext',eq'⟩ := ih vh
      exact ⟨u,by simp [traceSaturate,run,ne,run'],uh,Trace.extends_trans ext ext',
        by simp [saturate,same,eq',eq]⟩

theorem zip_refs (f : Formula) : ∀ e∈f.zipIdx,f[e.2]?=some e.1 := by
  intro e he
  rcases e with ⟨c,i⟩
  obtain ⟨_,il,eq⟩ := List.mem_zipIdx he
  simp only [Nat.zero_add,Nat.sub_zero] at il eq
  rw [List.getElem?_eq_getElem il,eq]

theorem allowed_zip (n d : Nat) (f : Formula) : allowed n d f.zipIdx=initial n d f := by
  unfold allowed initial
  conv => rhs; rw [←List.zipIdx_map_fst 0 f,List.filter_map,List.map_map]
  rfl

theorem trace_final_spec {n d : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    ∃ t,traceFinal n d f=some t ∧ t.Valid n d f ∧ t.polys=finalBasis n d f := by
  obtain ⟨v,run,vh,ext,eq⟩ := input_trace_spec bd (empty_trace_valid n d f) f.zipIdx (zip_refs f)
  obtain ⟨t,run',th,ext',eq'⟩ := trace_saturate_spec vh ((basis n d).length+1)
  refine ⟨t,by simp [traceFinal,run,run'],th,?_⟩
  rw [eq',eq,allowed_zip]
  rfl

theorem finish_complete {n d : Nat} {f : Formula} {t : Trace} (h : t.Valid n d f)
    (check : Refutation.boundedCheck n f=true) (mem : InSpan n d t.polys (constant n 1)) :
    ∃ ss,finish n d f t=some ss := by
  obtain ⟨w,wl,eq⟩ := mem
  have fit := vectors_width n d t.polys
  have col := (target_exact fit (coefficient_length _ _) w).mpr eq
  have len : w.length=t.entries.length := by simpa [vectors,Trace.polys] using wl
  obtain ⟨a,sol⟩ := Affine.solve_complete (target_bounded _ _ _) (by simpa [vectors,Trace.polys] using len) col
  have fm : finalMask n d t=some a := by simpa [finalMask,vectors,Trace.polys] using sol
  have sa := Affine.solve_sound (target_bounded _ _ _) sol
  have eq' := (target_exact fit (coefficient_length _ _) a).mp sa.2
  have nonempty : t.entries≠[] := by
    intro z
    have wz : w=[] := List.length_eq_zero_iff.mp (by simpa [vectors,Trace.polys,z] using wl)
    have ce : coefficients (basis n d) (constant n 1)=List.replicate (basis n d).length false := by
      simpa [wz,sum] using eq.symm
    have v : List.replicate n false∈basis n d := zero_mem n d
    have a := List.map_eq_replicate_iff.mp ce (List.replicate n false) v
    simp [constant,coefficient,odd_one] at a
  cases es : t.entries with
  | nil => contradiction
  | cons e rest =>
    have he : t.entries.head?=some e := by rw [es]; rfl
    have er := h.2 e (by simp [es])
    obtain ⟨p,ref,pc,_,_⟩ := er
    obtain ⟨out,q,run,qr,qc,qe⟩ := realize_spec (f := f) ref pc h.2 a
    let ss := (realize t.rows.length e.1 t.entries a).1
    let i := (realize t.rows.length e.1 t.entries a).2
    have cap : degreeOK n d (combo a t.polys)=true := combo_degree (trace_polys_cap h) a
    have cEq : coefficients (basis n d) (combo a t.polys)=coefficients (basis n d) (constant n 1) := by
      rw [combo_coefficients]
      exact eq'
    have sem : Equivalent n q (constant n 1) :=
      fun x xl => (qe x xl).trans (low_equiv cap (degree_constant n d) cEq x xl)
    let zero := reduce (q++q)
    have zc : degreeOK n d zero=true := cap_reduce (cap_append qc qc)
    have qadd := next_add (f := f) qr qr zc
    have outlen : out.length=t.rows.length+ss.length := replay_count run
    have zref : (out++[zero])[t.rows.length+ss.length]?=some zero := by rw [←outlen]; simp
    have final : reduce (q++zero)=constant n 1 := by
      apply reduced_constant (by
        intro v hv
        exact (List.mem_append.mp hv).elim (degreeOK_fits qc v) (degreeOK_fits zc v))
      intro x xl
      rw [eval_append,odd_add,show odd (eval x zero)=false by
        rw [odd_reduce,eval_append,odd_add]; cases odd (eval x q) <;> rfl,sem x xl]
      cases odd (eval x (constant n 1)) <;> rfl
    have fcap : degreeOK n d (reduce (q++zero))=true := by rw [final]; exact degree_constant n d
    have qlast := next_add (f := f) (get_append_left (ys := [zero]) qr) zref fcap
    let proof := t.steps++ss++[.add i i,.add i (t.rows.length+ss.length)]
    have plays : replay n d f proof []=some (out++[zero]++[constant n 1]) := by
      unfold proof
      rw [replay_append,replay_append,h.1]
      change (replay n d f ss t.rows >>= replay n d f [.add i i,.add i (t.rows.length+ss.length)])=_
      rw [run]
      change replay n d f [.add i i,.add i (t.rows.length+ss.length)] out=_
      simp only [replay]
      have qa : next n d f out (.add i i)=some zero := qadd
      rw [qa]
      change (next n d f (out++[zero]) (.add i (t.rows.length+ss.length)) >>= fun p => some ((out++[zero])++[p]))=_
      rw [qlast,final]
      rfl
    have ok : Calculus.verify n d f proof=true := by
      unfold Calculus.verify
      rw [check,plays]
      simp
    refine ⟨proof,?_⟩
    unfold finish
    rw [fm]
    change (do
      let e ← t.entries.head?
      let (ss,i) := realize t.rows.length e.1 t.entries a
      let fresh := t.rows.length+ss.length
      let proof := t.steps++ss++[.add i i,.add i fresh]
      if Calculus.verify n d f proof then some proof else none)=some proof
    rw [he]
    change (if Calculus.verify n d f proof then some proof else none)=some proof
    simp [ok]

theorem export_complete {n d : Nat} {f : Formula} (h : detect n d f=true) :
    ∃ ss,exportProof n d f=some ss := by
  obtain ⟨check,yes⟩ := Bool.and_eq_true_iff.mp h
  have bd := (Refutation.bounded_check_iff n f).mp check
  obtain ⟨t,run,valid,eq⟩ := trace_final_spec (d := d) bd
  have mem : InSpan n d t.polys (constant n 1) := by
    rw [eq]
    exact (member_exact (vectors_width n d (finalBasis n d f)) (coefficient_length _ _)).mp yes
  obtain ⟨ss,ok⟩ := finish_complete valid check mem
  exact ⟨ss,by simp [exportProof,check,run,ok]⟩

theorem exported_iff_detect {n d : Nat} {f : Formula} :
    (∃ ss,exportProof n d f=some ss) ↔ detect n d f=true :=
  ⟨fun ⟨_,h⟩ => detect_of_verify (export_verified h),export_complete⟩

theorem exported_iff_numbered {n d : Nat} {f : Formula} :
    (∃ ss,exportProof n d f=some ss) ↔ ∃ ss,Calculus.verify n d f ss=true :=
  ⟨fun ⟨ss,h⟩ => ⟨ss,export_verified h⟩,fun ⟨_,h⟩ => export_complete (detect_of_verify h)⟩

theorem exported_full_iff {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    (∃ ss,exportProof n n f=some ss) ↔ ¬ Satisfiable f :=
  exported_iff_detect.trans (detect_full bd)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
