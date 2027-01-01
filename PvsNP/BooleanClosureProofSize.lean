import PvsNP.BooleanClosureTraceComplete

/-! Proof-line accounting for the exporter. A dependent candidate
adds no instructions; each independent row contributes one input
or at most B+2 add/multiply instructions. The concluding constant
uses at most B+3 further instructions. This is a certificate-size
bound, not an unrestricted solving-time bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem realize_length (fresh fallback : Nat) (es : List Entry) (w : Bits) :
    (realize fresh fallback es w).1.length≤es.length+1 := by
  have len : (selected es w).length≤es.length := Affine.Dual.pick_length es w
  unfold realize
  cases sel : selected es w with
  | nil => simp
  | cons e rest =>
    rw [sel] at len
    rw [sum_steps_count,List.length_map]
    simp at len
    omega

def Trace.Cost (b : Nat) (t : Trace) : Prop :=
  t.steps.length≤t.entries.length*(b+2)

theorem empty_cost (b : Nat) : emptyTrace.Cost b := by simp [Trace.Cost,emptyTrace]

theorem record_cost {n d b : Nat} {f : Formula} {t u : Trace} {p : Poly} {ss : List Step} {i : Nat}
    (h : t.Cost b) (len : ss.length≤b+2) (run : record n d f t p ss i=some u) :
    u.Cost b := by
  unfold record at run
  by_cases mem : memberPoly n d t p=true
  · simp [mem] at run
    subst u
    exact h
  · have no : memberPoly n d t p=false := Bool.eq_false_iff.mpr mem
    simp only [no,Bool.false_eq_true,ite_false] at run
    cases e : replay n d f ss t.rows with
    | none => simp [e] at run
    | some rows =>
      cases q : rows[i]? with
      | none => simp [e,q] at run
      | some v =>
        simp [e,q] at run
        obtain ⟨_,eq⟩ := run
        subst u
        unfold Trace.Cost at h ⊢
        simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

theorem input_trace_cost {n d b : Nat} {f : Formula} {t u : Trace} {cs : List (Clause × Nat)}
    (h : t.Cost b) (run : inputTrace n d f cs t=some u) : u.Cost b := by
  induction cs generalizing t with
  | nil => simp [inputTrace] at run; subst u; exact h
  | cons e cs ih =>
    rcases e with ⟨c,i⟩
    simp only [inputTrace] at run
    by_cases guard : (InterfaceTable.clauseScope c).length≤d
    · simp only [guard,ite_true] at run
      cases r : record n d f t (reduce (clauseFalse n c)) [.input i] t.rows.length with
      | none => simp [r] at run
      | some v =>
        exact ih (record_cost h (by simp) r) (by simpa [r] using run)
    · simp only [guard,ite_false] at run
      exact ih h run

theorem derive_mask_cost {n d b : Nat} {f : Formula} {es : List Entry} {l : Literal}
    {w : Bits} {t u : Trace} (h : t.Cost b) (eb : es.length≤b)
    (run : deriveMask n d f es l w t=some u) : u.Cost b := by
  unfold deriveMask at run
  cases e : realize t.rows.length ((es.head?.map Prod.fst).getD 0) es w with
  | mk ss i =>
    have len := realize_length t.rows.length ((es.head?.map Prod.fst).getD 0) es w
    rw [e] at len
    change ss.length≤es.length+1 at len
    have le : (ss++[Step.multiply i l]).length≤b+2 := by simp; omega
    exact record_cost h le (by simpa [e] using run)

theorem derive_masks_cost {n d b : Nat} {f : Formula} {es : List Entry} {l : Literal}
    {ws : List Bits} {t u : Trace} (h : t.Cost b) (eb : es.length≤b)
    (run : deriveMasks n d f es l ws t=some u) : u.Cost b := by
  induction ws generalizing t with
  | nil => simp [deriveMasks] at run; subst u; exact h
  | cons w ws ih =>
    simp only [deriveMasks] at run
    cases r : deriveMask n d f es l w t with
    | none => simp [r] at run
    | some v => exact ih (derive_mask_cost h eb r) (by simpa [r] using run)

theorem derive_literals_cost {n d b : Nat} {f : Formula} {es : List Entry} {ls : List Literal}
    {t u : Trace} (h : t.Cost b) (eb : es.length≤b)
    (run : deriveLiterals n d f es ls t=some u) : u.Cost b := by
  induction ls generalizing t with
  | nil => simp [deriveLiterals] at run; subst u; exact h
  | cons l ls ih =>
    simp only [deriveLiterals] at run
    cases r : deriveMasks n d f es l (legalMasks n d (es.map Prod.snd) l) t with
    | none => simp [r] at run
    | some v => exact ih (derive_masks_cost h eb r) (by simpa [r] using run)

theorem trace_saturate_cost {n d : Nat} {f : Formula} {t u : Trace} {k : Nat}
    (h : t.Valid n d f) (ok : BasisOK n d t.polys)
    (cost : t.Cost (basis n d).length)
    (run : traceSaturate n d f k t=some u) : u.Cost (basis n d).length := by
  induction k generalizing t with
  | zero => simp [traceSaturate] at run; subst u; exact cost
  | succ k ih =>
    obtain ⟨v,rr,vh,_,eq⟩ := trace_round_spec h
    have eb : t.entries.length≤(basis n d).length := by simpa [Trace.polys] using basis_count_bound ok
    have vc := derive_literals_cost cost eb rr
    have vb : BasisOK n d v.polys := by rw [eq]; exact (round_spec ok).1
    simp only [traceSaturate,rr] at run
    by_cases same : t.entries.length=v.entries.length
    · simp [same] at run; subst u; exact cost
    · exact ih vh vb vc (by simpa [same] using run)

theorem trace_final_cost {n d : Nat} {f : Formula} {t : Trace}
    (bd : BooleanPolynomial.Bounded n f) (run : traceFinal n d f=some t) :
    t.Cost (basis n d).length := by
  obtain ⟨v,rr,vh,_,eq⟩ := input_trace_spec bd (empty_trace_valid n d f) f.zipIdx (zip_refs f)
  have vc := input_trace_cost (empty_cost (basis n d).length) rr
  have vb : BasisOK n d v.polys := by
    rw [eq,allowed_zip]
    exact (extend_spec (empty_basis n d) (initial_cap bd)).1
  exact trace_saturate_cost vh vb vc (by simpa [traceFinal,rr] using run)

theorem final_trace_size {n d : Nat} {f : Formula} {t : Trace}
    (bd : BooleanPolynomial.Bounded n f) (run : traceFinal n d f=some t) :
    t.entries.length≤(basis n d).length ∧
      t.steps.length≤(basis n d).length*((basis n d).length+2) := by
  obtain ⟨u,e,_,eq⟩ := trace_final_spec (d := d) bd
  rw [run] at e
  have same := Option.some.inj e
  subst u
  have eb : t.entries.length≤(basis n d).length := by
    have b := basis_count_bound (final_spec (d := d) bd).1
    rw [←eq] at b
    simpa [Trace.polys] using b
  exact ⟨eb,Nat.le_trans (trace_final_cost bd run) (Nat.mul_le_mul_right _ eb)⟩

theorem finish_size {n d : Nat} {f : Formula} {t : Trace} {ss : List Step}
    (h : finish n d f t=some ss) :
    ss.length≤t.steps.length+t.entries.length+3 := by
  unfold finish at h
  cases m : finalMask n d t with
  | none => simp [m] at h
  | some w =>
    cases e : t.entries.head? with
    | none => simp [m,e] at h
    | some r =>
      cases c : realize t.rows.length r.1 t.entries w with
      | mk proof i =>
        have len := realize_length t.rows.length r.1 t.entries w
        rw [c] at len
        change proof.length≤t.entries.length+1 at len
        simp [m,e,c] at h
        rw [←h.2]
        simp
        omega

theorem export_size {n d : Nat} {f : Formula} {ss : List Step}
    (h : exportProof n d f=some ss) :
    ss.length≤((basis n d).length+1)*((basis n d).length+3) := by
  unfold exportProof at h
  split at h
  next check =>
    have bd := (Refutation.bounded_check_iff n f).mp check
    cases e : traceFinal n d f with
    | none => simp [e] at h
    | some t =>
      have z := finish_size (by simpa [e] using h : finish n d f t=some ss)
      obtain ⟨eb,sb⟩ := final_trace_size bd e
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] at ⊢
      rw [Nat.mul_add] at sb
      omega
  next => contradiction

theorem capped_certificate_size {n d : Nat} {f : Formula}
    (h : ∃ ss,Calculus.verify n d f ss=true) :
    ∃ ss,Calculus.verify n d f ss=true ∧
      ss.length≤((basis n d).length+1)*((basis n d).length+3) := by
  obtain ⟨ss,e⟩ := exported_iff_numbered.mpr h
  exact ⟨ss,export_verified e,export_size e⟩

theorem capped_certificate_polynomial {n d : Nat} {f : Formula}
    (h : ∃ ss,Calculus.verify n d f ss=true) :
    ∃ ss,Calculus.verify n d f ss=true ∧
      ss.length≤((n+1)^d+1)*((n+1)^d+3) := by
  obtain ⟨ss,yes,size⟩ := capped_certificate_size h
  have b := basis_count n d
  exact ⟨ss,yes,Nat.le_trans size
    (Nat.mul_le_mul (Nat.add_le_add_right b 1) (Nat.add_le_add_right b 3))⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
