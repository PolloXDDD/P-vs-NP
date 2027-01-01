import PvsNP.BooleanClosureCost

/-! Provenance for an arbitrary linear combination. These are actual
numbered checker instructions, not trusted algebraic row labels.
The checker may order reduced monomials differently, so the invariant
is equality as Boolean functions modulo two. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

abbrev Entry := Nat × Poly

def ValidRefs (n d : Nat) (rows : List Poly) (es : List Entry) : Prop :=
  ∀ e∈es, ∃ q : Poly, rows[e.1]?=some q ∧ degreeOK n d q=true ∧
    degreeOK n d e.2=true ∧ Equivalent n q e.2

def appendPoly : List Entry → Poly
  | [] => []
  | e::es => e.2++appendPoly es

def sumSteps (fresh acc : Nat) : List Nat → List Step × Nat
  | [] => ([],acc)
  | i::is =>
    let tail := sumSteps (fresh+1) fresh is
    (.add acc i::tail.1,tail.2)

theorem sum_steps_count (fresh acc : Nat) (is : List Nat) :
    (sumSteps fresh acc is).1.length=is.length := by
  induction is generalizing fresh acc with
  | nil => rfl
  | cons i is ih => simp [sumSteps,ih]

theorem refs_extend {n d : Nat} {rows tail : List Poly} {es : List Entry}
    (h : ValidRefs n d rows es) : ValidRefs n d (rows++tail) es := by
  intro e he
  obtain ⟨q,hq,cap,ecap,eq⟩ := h e he
  exact ⟨q,get_append_left hq,cap,ecap,eq⟩

theorem refs_subset {n d : Nat} {rows : List Poly} {es sub : List Entry}
    (h : ValidRefs n d rows es) (inc : sub⊆es) : ValidRefs n d rows sub :=
  fun e he => h e (inc he)

theorem cap_append {n d : Nat} {p q : Poly} (hp : degreeOK n d p=true)
    (hq : degreeOK n d q=true) : degreeOK n d (p++q)=true := by
  unfold degreeOK at *
  rw [List.all_append,hp,hq]
  rfl

theorem cap_reduce {n d : Nat} {p : Poly} (h : degreeOK n d p=true) :
    degreeOK n d (reduce p)=true :=
  degree_of_equiv (degreeOK_fits h) (degreeOK_fits h) (fun _ _ => rfl) h

theorem append_cap {n d : Nat} {rows : List Poly} {es : List Entry}
    (h : ValidRefs n d rows es) : degreeOK n d (appendPoly es)=true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact cap_append (h e (by simp)).choose_spec.2.2.1
      (ih (fun e he => h e (by simp [he])))

theorem equiv_append {n : Nat} {p q r s : Poly}
    (e : Equivalent n p q) (f : Equivalent n r s) :
    Equivalent n (p++r) (q++s) := by
  intro a al
  rw [eval_append,eval_append,odd_add,odd_add,e a al,f a al]

theorem fold_replay {n d : Nat} {f : Formula} {rows : List Poly} {es : List Entry}
    {i : Nat} {p : Poly} (ref : rows[i]?=some p) (cap : degreeOK n d p=true)
    (valid : ValidRefs n d rows es) :
    ∃ out q,
      replay n d f (sumSteps rows.length i (es.map Prod.fst)).1 rows=some out ∧
      out[(sumSteps rows.length i (es.map Prod.fst)).2]?=some q ∧
      degreeOK n d q=true ∧ Equivalent n q (p++appendPoly es) := by
  induction es generalizing rows i p with
  | nil => exact ⟨rows,p,rfl,ref,cap,by intro a al; simp [appendPoly]⟩
  | cons e es ih =>
    obtain ⟨v,hv,vc,ec,eq⟩ := valid e (by simp)
    let r := reduce (p++v)
    have rc : degreeOK n d r=true := cap_reduce (cap_append cap vc)
    have step := next_add (f := f) ref hv rc
    have rr : (rows++[r])[rows.length]?=some r := by simp
    have tvalid := refs_extend (tail := [r]) (refs_subset valid (by intro e he; simp [he] : es⊆e::es))
    obtain ⟨out,q,run,refer,qc,qe⟩ := ih rr rc tvalid
    refine ⟨out,q,?_,?_,qc,?_⟩
    · simp only [List.map_cons,sumSteps,replay,step]
      change replay n d f (sumSteps (rows.length+1) rows.length (es.map Prod.fst)).1 (rows++[r])=some out
      simpa using run
    · simp only [List.map_cons,sumSteps]
      simpa using refer
    · intro a al
      have qeq := qe a al
      rw [eval_append,odd_add,show odd (eval a r)=odd (eval a (p++v)) from odd_reduce _ _,
        eval_append,odd_add,eq a al] at qeq
      simpa only [appendPoly,eval_append,odd_add,Bool.xor_assoc] using qeq

def selected (es : List Entry) (w : Bits) : List Entry := Affine.Dual.pick es w

theorem selected_poly (es : List Entry) (w : Bits) :
    appendPoly (selected es w)=combo w (es.map Prod.snd) := by
  induction es generalizing w with
  | nil => cases w <;> rfl
  | cons e es ih =>
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> simp [selected,Affine.Dual.pick,appendPoly,combo,←ih]

/-- If the mask is nonempty use its first selected line as the
accumulator; if the mask selects nothing, derive zero from a valid
fallback reference. No instruction introduces an arbitrary row. -/
def realize (fresh fallback : Nat) (es : List Entry) (w : Bits) : List Step × Nat :=
  match selected es w with
  | [] => ([.add fallback fallback],fresh)
  | e::rest => sumSteps fresh e.1 (rest.map Prod.fst)

theorem realize_spec {n d : Nat} {f : Formula} {rows : List Poly} {es : List Entry}
    {fallback : Nat} {p : Poly} (fb : rows[fallback]?=some p) (pc : degreeOK n d p=true)
    (valid : ValidRefs n d rows es) (w : Bits) :
    ∃ out q,
      replay n d f (realize rows.length fallback es w).1 rows=some out ∧
      out[(realize rows.length fallback es w).2]?=some q ∧
      degreeOK n d q=true ∧ Equivalent n q (combo w (es.map Prod.snd)) := by
  have hs : ValidRefs n d rows (selected es w) := refs_subset valid (Affine.Dual.pick_subset es w)
  have eq := selected_poly es w
  cases sel : selected es w with
  | nil =>
    let q := reduce (p++p)
    have qc : degreeOK n d q=true := cap_reduce (cap_append pc pc)
    have add := next_add (f := f) fb fb qc
    refine ⟨rows++[q],q,?_,?_,qc,?_⟩
    · simp [realize,sel,replay,add,q]
    · simp [realize,sel]
    · intro a al
      rw [←eq,sel,appendPoly,odd_reduce,eval_append,odd_add]
      cases odd (eval a p) <;> rfl
  | cons e rest =>
    rw [sel] at hs
    obtain ⟨v,hv,vc,ec,ee⟩ := hs e (by simp)
    obtain ⟨out,q,run,ref,qc,qe⟩ := fold_replay (f := f) hv vc
      (refs_subset hs (by intro e he; simp [he] : rest⊆e::rest))
    refine ⟨out,q,by simpa [realize,sel] using run,by simpa [realize,sel] using ref,qc,?_⟩
    have qeq := equiv_append ee (fun a _ => rfl : Equivalent n (appendPoly rest) (appendPoly rest))
    intro a al
    rw [←eq,sel,appendPoly]
    exact (qe a al).trans (qeq a al)

/-- The same construction followed by a legal capped literal
multiplication realizes any legal overflow-kernel mask. -/
theorem realize_product {n d : Nat} {f : Formula} {rows : List Poly} {es : List Entry}
    {fallback : Nat} {p : Poly} {l : Literal}
    (fb : rows[fallback]?=some p) (pc : degreeOK n d p=true)
    (valid : ValidRefs n d rows es) (hl : l.index<n) (w : Bits)
    (legal : degreeOK n d (product n (combo w (es.map Prod.snd)) l)=true) :
    ∃ out q,
      replay n d f ((realize rows.length fallback es w).1++
        [.multiply (realize rows.length fallback es w).2 l]) rows=some out ∧
      out.getLast?=some q ∧ degreeOK n d q=true ∧
        Equivalent n q (product n (combo w (es.map Prod.snd)) l) := by
  obtain ⟨out,v,run,ref,vc,eq⟩ := realize_spec (f := f) fb pc valid w
  have h : ∀ u∈es.map Prod.snd,degreeOK n d u=true := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact (valid e he).choose_spec.2.2.1
  have ep := product_equiv (l := l) (degreeOK_fits vc) (degreeOK_fits (combo_degree h w)) eq
  have ep' : Equivalent n (mul v (literalFalse n l)) (product n (combo w (es.map Prod.snd)) l) :=
    fun a al => (ep a al).trans ((odd_reduce a _).symm)
  let q := product n v l
  have qc : degreeOK n d q=true :=
    degree_of_equiv (fits_mul (degreeOK_fits vc) (fits_literal _ _)) (degreeOK_fits legal) ep' legal
  have step := next_multiply (f := f) ref hl qc
  refine ⟨out++[q],q,?_,by simp,qc,?_⟩
  · rw [replay_append,run]
    simp [replay,step,q]
  · intro a al
    exact (odd_reduce a _).trans (ep' a al)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
