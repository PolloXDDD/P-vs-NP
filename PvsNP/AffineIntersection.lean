import PvsNP.AffineBasis

/-! Intersect affine spaces with new clause-failure equations. A
verified substitution into the free coordinates detects equations
already implied or refuted, avoiding another Gaussian pass. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

def rowForm (s : Space) (r : Row) : Row := combineForms r.1 s.key.forms

def constantForm (r : Row) : Bool := r.1.all (fun b => !b)

def impliedRow (s : Space) (r : Row) : Bool :=
  constantForm (rowForm s r) && (rowForm s r).2==r.2

def refutedRow (s : Space) (r : Row) : Bool :=
  constantForm (rowForm s r) && (rowForm s r).2!=r.2

theorem space_covers {n : Nat} {s : Space} {a : Bits}
    (h : s.Valid n) (len : a.length=n) (m : Model s.basis a) :
    ∃ w,w.length=s.key.free ∧ s.key.run w=a := by
  have e := h.2
  unfold canonical at e
  cases ep : buildPlan n s.basis with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    obtain ⟨w,wl,run⟩ := plan_covers h.1 len m ep
    rw [←e]
    exact ⟨w,wl,(signature_run p w wl).trans run⟩

theorem row_form_eval (s : Space) (r : Row) (w : Bits) :
    evalForm (rowForm s r) w=dot r.1 (s.key.run w) :=
  combine_forms_eval _ _ _

theorem constant_form_eval {r : Row} (h : constantForm r=true) (w : Bits) :
    evalForm r w=r.2 := by
  simp [evalForm,zero_dot r.1 w h]

theorem implied_row_sound {n : Nat} {s : Space} {r : Row} {a : Bits}
    (h : s.Valid n) (len : a.length=n) (m : Model s.basis a)
    (yes : impliedRow s r=true) : Holds r a := by
  obtain ⟨w,wl,run⟩ := space_covers h len m
  obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp yes
  have ev := row_form_eval s r w
  rw [run,constant_form_eval c w] at ev
  exact ev.symm.trans (by simpa using e)

theorem refuted_row_sound {n : Nat} {s : Space} {r : Row} {a : Bits}
    (h : s.Valid n) (len : a.length=n) (m : Model s.basis a)
    (yes : refutedRow s r=true) : ¬ Holds r a := by
  obtain ⟨w,wl,run⟩ := space_covers h len m
  obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp yes
  have ev := row_form_eval s r w
  rw [run,constant_form_eval c w] at ev
  intro hr
  have eq : (rowForm s r).2=r.2 := ev.trans hr
  simp [eq] at e

def intersect (n : Nat) (s : Space) (rs : System) : Option Space :=
  if rs.all (impliedRow s) then some s
  else if rs.any (refutedRow s) then none
  else normalizeSpace n (s.basis++rs)

def Space.test (s : Option Space) (a : Bits) : Bool :=
  match s with
  | none => false
  | some t => systemTest t.basis a

theorem intersect_valid {n : Nat} {s t : Space} {rs : System}
    (hs : s.Valid n) (hr : Bounded n rs) (e : intersect n s rs=some t) :
    t.Valid n := by
  unfold intersect at e
  split at e
  · have eq := Option.some.inj e
    subst t
    exact hs
  · split at e
    · contradiction
    · exact (normalize_space_valid (bounded_append hs.1 hr) e).1

theorem intersect_exact {n : Nat} {s : Space} {rs : System} {a : Bits}
    (hs : s.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    Space.test (intersect n s rs) a=(systemTest s.basis a && systemTest rs a) := by
  unfold intersect
  split
  next yes =>
    change systemTest s.basis a=(systemTest s.basis a && systemTest rs a)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,system_test_exact]
    exact ⟨fun m => ⟨m,fun r hm => implied_row_sound hs len m (List.all_eq_true.mp yes r hm)⟩,And.left⟩
  next no =>
    split
    next bad =>
      change false=(systemTest s.basis a && systemTest rs a)
      apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro ev
      rw [Bool.and_eq_true,system_test_exact,system_test_exact] at ev
      obtain ⟨m,m'⟩ := ev
      obtain ⟨r,hm,ref⟩ := List.any_eq_true.mp bad
      exact refuted_row_sound hs len m ref (m' r hm)
    next _ =>
      cases e : normalizeSpace n (s.basis++rs) with
      | none =>
        change false=(systemTest s.basis a && systemTest rs a)
        apply Eq.symm
        rw [←system_append]
        apply Bool.eq_false_iff.mpr
        intro m
        exact normalize_space_none (bounded_append hs.1 hr) e a len ((system_test_exact _ _).mp m)
      | some t =>
        change systemTest t.basis a=(systemTest s.basis a && systemTest rs a)
        rw [←system_append]
        apply Bool.eq_iff_iff.mpr
        rw [system_test_exact,system_test_exact]
        exact (normalize_space_valid (bounded_append hs.1 hr) e).2.1 a len

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

theorem valid_key_width {n : Nat} {s : Space} (h : s.Valid n) :
    s.key.forms.length=n ∧ (∀ r∈s.key.forms,r.1.length=s.key.free) := by
  have e := h.2
  unfold canonical at e
  cases ep : buildPlan n s.basis with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    rw [←e]
    exact ⟨(signature_width p).trans (plan_sound h.1 ep).1,signature_rows p⟩

theorem key_run_model {n : Nat} {s : Space} (h : s.Valid n)
    (w : Bits) (len : w.length=s.key.free) :
    (s.key.run w).length=n ∧ Model s.basis (s.key.run w) := by
  have e := h.2
  unfold canonical at e
  cases ep : buildPlan n s.basis with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    have wl : w.length=p.freeCount := len.trans (congrArg Key.free e).symm
    rw [←e,signature_run p w wl]
    exact ⟨(p.run_length w).trans (plan_sound h.1 ep).1,(plan_sound h.1 ep).2 w⟩

theorem row_form_bound {n : Nat} {s : Space} (h : s.Valid n) (r : Row) :
    (rowForm s r).1.length≤s.key.free :=
  combine_forms_bound _ _ _ (fun t ht => Nat.le_of_eq ((valid_key_width h).2 t ht))

theorem constant_form_complete {k : Nat} {r : Row} {b : Bool}
    (h : r.1.length≤k) (e : ∀ w : Bits,w.length=k → evalForm r w=b) :
    constantForm r=true ∧ r.2=b := by
  let z : Row := (List.replicate k false,b)
  have same : padRow k r=z := by
    apply row_extensional (pad_length h) (by simp [z])
    intro w len
    rw [pad_eval,e w len]
    simp [z,evalForm,zero_replicate_dot]
  have hb := congrArg Prod.snd same
  have hc := congrArg Prod.fst same
  change r.2=b at hb
  change pad k r.1=List.replicate k false at hc
  have eq : (pad k r.1).all (fun x => !x)=true := by rw [hc]; simp
  simp [pad,List.all_append] at eq
  exact ⟨by simpa [constantForm] using eq,hb⟩

/-- The constant-form shortcut recognizes every implied equation,
not only some sufficient pattern. Its refutation counterpart is exact
as well. No enumeration of seeds is used by either test. -/
theorem implied_row_iff {n : Nat} {s : Space} {r : Row} (hs : s.Valid n) :
    impliedRow s r=true ↔ ∀ a : Bits,a.length=n → Model s.basis a → Holds r a := by
  constructor
  · intro h a len m
    exact implied_row_sound hs len m h
  · intro h
    have e : ∀ w : Bits,w.length=s.key.free → evalForm (rowForm s r) w=r.2 := by
      intro w len
      have q := key_run_model hs w len
      exact (row_form_eval s r w).trans (h _ q.1 q.2)
    obtain ⟨c,eq⟩ := constant_form_complete (row_form_bound hs r) e
    simp [impliedRow,c,eq]

theorem refuted_row_iff {n : Nat} {s : Space} {r : Row} (hs : s.Valid n) :
    refutedRow s r=true ↔ ∀ a : Bits,a.length=n → Model s.basis a → ¬ Holds r a := by
  constructor
  · intro h a len m
    exact refuted_row_sound hs len m h
  · intro h
    have e : ∀ w : Bits,w.length=s.key.free → evalForm (rowForm s r) w= !r.2 := by
      intro w len
      have q := key_run_model hs w len
      rw [row_form_eval]
      have ne := h _ q.1 q.2
      unfold Holds at ne
      cases e : dot r.1 (s.key.run w) <;> cases b : r.2 <;> simp_all
    obtain ⟨c,eq⟩ := constant_form_complete (row_form_bound hs r) e
    cases b : r.2 <;> simp [refutedRow,c,eq,b]

end PvsNP.CNF.Affine
