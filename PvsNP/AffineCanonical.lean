import PvsNP.AffineCount

/-! Canonical affine spaces via the fixed-order Gaussian plan. The
raw pivot rows can depend on input order. The free dimension and
parameterized function do not: equivalence of model sets forces the
same free/pivot decision at every column. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

def Equiv (n : Nat) (r s : System) : Prop :=
  ∀ a : Bits,a.length=n → (Model r a ↔ Model s a)

theorem reduce_exists (rs : System) (a : Bits) :
    Model (reduce rs (select rs)) a ↔ ∃ b,Model rs (b::a) := by
  cases ep : select rs with
  | none =>
    constructor
    · intro m
      exact ⟨false,(reduce_none_exact (no_pivot ep)).mp m⟩
    · rintro ⟨b,m⟩
      exact (reduce_none_exact (no_pivot ep)).mpr m
  | some r =>
    have h := selected ep
    constructor
    · intro m
      exact ⟨_,(reduce_some_exact h.2 (pivot_holds h.2 a)).mp m⟩
    · rintro ⟨b,m⟩
      exact (reduce_some_exact h.2 (m r h.1)).mpr m

theorem reduce_equiv {n : Nat} {r s : System} (h : Equiv (n+1) r s) :
    Equiv n (reduce r (select r)) (reduce s (select s)) := by
  intro a len
  rw [reduce_exists,reduce_exists]
  exact exists_congr (fun b => h (b::a) (by simp [len]))

theorem select_bounded {n : Nat} {rs : System} (h : Bounded (n+1) rs) :
    Bounded n (reduce rs (select rs)) :=
  reduce_bounded h (fun _ e => (selected e).1)

theorem pivot_disagrees {n : Nat} {r s : System} {p : Row} {a : Bits}
    (h : Equiv (n+1) r s) (len : a.length=n)
    (er : select r=none) (es : select s=some p)
    (m : Model (reduce r none) a) : False := by
  have hr : Model r (false::a) := (reduce_none_exact (no_pivot er)).mp m
  have hr' : Model r (true::a) := (reduce_none_exact (no_pivot er)).mp m
  have hs := (h (false::a) (by simp [len])).mp hr
  have hs' := (h (true::a) (by simp [len])).mp hr'
  have hp := selected es
  have b := pivot_unique hp.2 (hs p hp.1)
  have b' := pivot_unique hp.2 (hs' p hp.1)
  exact Bool.noConfusion (b.trans b'.symm)

theorem Equiv.symm {n : Nat} {r s : System} (h : Equiv n r s) :
    Equiv n s r := fun a len => (h a len).symm

theorem plan_equiv {n : Nat} {r s : System} {p q : Plan}
    (hr : Bounded n r) (hs : Bounded n s)
    (eq : Equiv n r s) (ep : buildPlan n r=some p) (eq' : buildPlan n s=some q) :
    p.freeCount=q.freeCount ∧ ∀ w,p.run w=q.run w := by
  induction n generalizing r s p q with
  | zero =>
    unfold buildPlan at ep eq'
    split at ep <;> try contradiction
    split at eq' <;> try contradiction
    have e := Option.some.inj ep
    have e' := Option.some.inj eq'
    subst p; subst q
    exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    have rb := select_bounded hr
    have sb := select_bounded hs
    have te := reduce_equiv eq
    cases er : select r <;> cases es : select s
    · rw [er] at rb
      rw [es] at sb
      rw [er,es] at te
      unfold buildPlan at ep eq'
      simp only [er,es] at ep eq'
      cases tr : buildPlan n (reduce r none) with
      | none => simp [tr] at ep
      | some t =>
        cases ts : buildPlan n (reduce s none) with
        | none => simp [ts] at eq'
        | some u =>
          simp only [tr,Option.map_some,Option.some.injEq] at ep
          simp only [ts,Option.map_some,Option.some.injEq] at eq'
          subst p; subst q
          have a := ih rb sb te tr ts
          exact ⟨by simp [Plan.freeCount,a.1],fun w => by simp [Plan.run,a.2]⟩
    · next z =>
      unfold buildPlan at ep
      simp only [er] at ep
      rw [er] at rb
      cases tr : buildPlan n (reduce r none) with
      | none => simp [tr] at ep
      | some t =>
        have a := plan_sound rb tr
        exact False.elim (pivot_disagrees eq ((t.run_length []).trans a.1) er es (a.2 []))
    · next z =>
      unfold buildPlan at eq'
      simp only [es] at eq'
      rw [es] at sb
      cases ts : buildPlan n (reduce s none) with
      | none => simp [ts] at eq'
      | some t =>
        have a := plan_sound sb ts
        exact False.elim (pivot_disagrees eq.symm ((t.run_length []).trans a.1) es er (a.2 []))
    · next z y =>
      rw [er] at rb
      rw [es] at sb
      rw [er,es] at te
      unfold buildPlan at ep eq'
      simp only [er,es] at ep eq'
      cases tr : buildPlan n (reduce r (some z)) with
      | none => simp [tr] at ep
      | some t =>
        cases ts : buildPlan n (reduce s (some y)) with
        | none => simp [ts] at eq'
        | some u =>
          simp only [tr,Option.map_some,Option.some.injEq] at ep
          simp only [ts,Option.map_some,Option.some.injEq] at eq'
          subst p; subst q
          have a := ih rb sb te tr ts
          refine ⟨a.1,?_⟩
          intro w
          have h := selected er
          have rt := plan_sound rb tr
          have st := plan_sound sb ts
          have m : Model r (Bool.xor y.2 (dot y.1.tail (u.run w))::u.run w) :=
            (eq _ (by simp [u.run_length,st.1])).mpr
              ((reduce_some_exact (selected es).2 (pivot_holds (selected es).2 (u.run w))).mp (st.2 w))
          have same := pivot_unique h.2 (m z h.1)
          change Bool.xor z.2 (dot z.1.tail (t.run w))::t.run w=
            Bool.xor y.2 (dot y.1.tail (u.run w))::u.run w
          rw [a.2 w,←same]

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

def pad (n : Nat) (cs : Bits) : Bits :=
  cs++List.replicate (n-cs.length) false

def padRow (n : Nat) (r : Row) : Row := (pad n r.1,r.2)

theorem zero_replicate_dot (n : Nat) (w : Bits) : dot (List.replicate n false) w=false := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w <;> simp [List.replicate_succ,dot,ih]

theorem dot_append_zeros (cs w : Bits) (k : Nat) :
    dot (cs++List.replicate k false) w=dot cs w := by
  induction cs generalizing w with
  | nil => cases w <;> simp [dot,zero_replicate_dot]
  | cons c cs ih =>
    cases w <;> simp [dot,ih]

theorem pad_eval (n : Nat) (r : Row) (w : Bits) :
    evalForm (padRow n r) w=evalForm r w := by
  simp [padRow,pad,evalForm,dot_append_zeros]

theorem pad_length {n : Nat} {cs : Bits} (h : cs.length≤n) :
    (pad n cs).length=n := by simp [pad]; omega

/-- Equal evaluation functions on the entire Boolean cube have
identical full-width affine coefficients and constant. The proof
compares false/true extensions inductively; the algorithm never
enumerates that cube. -/
theorem row_extensional {n : Nat} {r s : Row}
    (hr : r.1.length=n) (hs : s.1.length=n)
    (h : ∀ w : Bits,w.length=n → evalForm r w=evalForm s w) : r=s := by
  induction n generalizing r s with
  | zero =>
    obtain ⟨cs,b⟩ := r
    obtain ⟨ds,c⟩ := s
    have e := List.length_eq_zero_iff.mp hr
    change cs=[] at e
    have e' := List.length_eq_zero_iff.mp hs
    change ds=[] at e'
    subst cs; subst ds
    have z := h [] rfl
    have eq : b=c := by simpa [evalForm,dot] using z
    subst c
    rfl
  | succ n ih =>
    obtain ⟨cs,b⟩ := r
    obtain ⟨ds,c⟩ := s
    cases cs with
    | nil => simp at hr
    | cons x xs =>
      cases ds with
      | nil => simp at hs
      | cons y ys =>
        have hx : xs.length=n := by simpa using hr
        have hy : ys.length=n := by simpa using hs
        have tail : (xs,b)=(ys,c) := ih hx hy (fun w len => by
          have e := h (false::w) (by simp [len])
          simpa [evalForm,dot] using e)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj tail
        have test := h (true::List.replicate n false) (by simp)
        have eq : x=y := by
          change Bool.xor b (Bool.xor (x && true) (dot xs (List.replicate n false)))=
            Bool.xor b (Bool.xor (y && true) (dot xs (List.replicate n false))) at test
          cases x <;> cases y <;> cases b <;> cases dot xs (List.replicate n false) <;> simp_all
        subst y
        rfl

structure Key where
  free : Nat
  forms : List Row
  deriving DecidableEq, Repr

def signature (p : Plan) : Key :=
  ⟨p.freeCount,p.forms.map (padRow p.freeCount)⟩

def Key.run (k : Key) (w : Bits) : Bits :=
  k.forms.map (fun r => evalForm r w)

theorem signature_run (p : Plan) (w : Bits) (h : w.length=p.freeCount) :
    (signature p).run w=p.run w := by
  simp [Key.run,signature,List.map_map,Function.comp_def,pad_eval,p.forms_eval w h]

theorem signature_width (p : Plan) : (signature p).forms.length=p.width := by
  simp [signature,p.forms_length]

theorem signature_rows (p : Plan) : ∀ r∈(signature p).forms,r.1.length=p.freeCount := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact pad_length (p.forms_bound s hs)

theorem forms_extensional {n : Nat} {r s : List Row}
    (len : r.length=s.length)
    (hr : ∀ x∈r,x.1.length=n) (hs : ∀ x∈s,x.1.length=n)
    (h : ∀ w : Bits,w.length=n → r.map (fun t => evalForm t w)=s.map (fun t => evalForm t w)) :
    r=s := by
  induction r generalizing s with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a r ih =>
    cases s with
    | nil => simp at len
    | cons b s =>
      have eq : a=b := row_extensional (hr a (by simp)) (hs b (by simp))
        (fun w wl => (List.cons.inj (h w wl)).1)
      have tail := ih (by simpa using len)
        (fun x hx => hr x (by simp [hx])) (fun x hx => hs x (by simp [hx]))
        (fun w wl => (List.cons.inj (h w wl)).2)
      rw [eq,tail]

theorem signature_equiv {n : Nat} {r s : System} {p q : Plan}
    (hr : Bounded n r) (hs : Bounded n s)
    (eq : Equiv n r s) (ep : buildPlan n r=some p) (eq' : buildPlan n s=some q) :
    signature p=signature q := by
  have pe := plan_equiv hr hs eq ep eq'
  have width := (plan_sound hr ep).1.trans (plan_sound hs eq').1.symm
  have formEq : (signature p).forms=(signature q).forms := by
    apply forms_extensional (n:=p.freeCount)
    · rw [signature_width,signature_width,width]
    · exact signature_rows p
    · intro x hx
      rw [pe.1]
      exact signature_rows q x hx
    · intro w wl
      change (signature p).run w=(signature q).run w
      rw [signature_run p w wl,signature_run q w (wl.trans pe.1),pe.2]
  change Key.mk p.freeCount (signature p).forms=Key.mk q.freeCount (signature q).forms
  rw [pe.1,formEq]

theorem signature_equiv_back {n : Nat} {r s : System} {p q : Plan}
    (hr : Bounded n r) (hs : Bounded n s)
    (ep : buildPlan n r=some p) (eq' : buildPlan n s=some q)
    (same : signature p=signature q) : Equiv n r s := by
  have free : p.freeCount=q.freeCount := congrArg Key.free same
  intro a len
  constructor
  · intro m
    obtain ⟨w,wl,run⟩ := plan_covers hr len m ep
    have e : p.run w=q.run w := by
      rw [←signature_run p w wl,←signature_run q w (wl.trans free),same]
    rw [←run,e]
    exact (plan_sound hs eq').2 w
  · intro m
    obtain ⟨w,wl,run⟩ := plan_covers hs len m eq'
    have e : q.run w=p.run w := by
      rw [←signature_run q w wl,←signature_run p w (wl.trans free.symm),same]
    rw [←run,e]
    exact (plan_sound hr ep).2 w

def canonical (n : Nat) (rs : System) : Option Key :=
  (buildPlan n rs).map signature

/-- Both inconsistent systems use none; all consistent systems with
identical model sets have exactly the same finite key, and conversely. -/
theorem canonical_iff {n : Nat} {r s : System}
    (hr : Bounded n r) (hs : Bounded n s) :
    canonical n r=canonical n s ↔ Equiv n r s := by
  unfold canonical
  cases er : buildPlan n r <;> cases es : buildPlan n s
  · constructor
    · intro _ a len
      exact ⟨fun m => False.elim (plan_inconsistent hr len m er),
        fun m => False.elim (plan_inconsistent hs len m es)⟩
    · intro _; rfl
  · next q =>
    have a := plan_sound hs es
    constructor
    · intro e; contradiction
    · intro e
      have m := (e (q.run []) ((q.run_length []).trans a.1)).mpr (a.2 [])
      exact False.elim (plan_inconsistent hr ((q.run_length []).trans a.1) m er)
  · next p =>
    have a := plan_sound hr er
    constructor
    · intro e; contradiction
    · intro e
      have m := (e (p.run []) ((p.run_length []).trans a.1)).mp (a.2 [])
      exact False.elim (plan_inconsistent hs ((p.run_length []).trans a.1) m es)
  · next p q =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨signature_equiv_back hr hs er es,fun eq => signature_equiv hr hs eq er es⟩

end PvsNP.CNF.Affine
