import PvsNP.BooleanClosureOperator

/-! Executable row-span membership via the verified Gaussian solver.
A new row is kept only if it increases the independent row count. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Affine (addBits dot Model)
open Affine.Fourier (dot_symm dot_right_zero xor_self_word)
open ParityProjection (value words)

def targetColumns (m : Nat) (rs : List Bits) (t : Bits) : Affine.System :=
  (List.range m).map fun i => (rs.map (value · i),value t i)

theorem target_bounded (m : Nat) (rs : List Bits) (t : Bits) :
    Affine.Bounded rs.length (targetColumns m rs t) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem target_exact {m : Nat} {rs : List Bits} {t : Bits}
    (h : Width m rs) (tl : t.length=m) (w : Bits) :
    Model (targetColumns m rs t) w ↔ sum m w rs=t := by
  constructor
  · intro mod
    apply value_ext ((sum_length h w).trans tl.symm)
    intro i
    rw [sum_value]
    by_cases il : i<m
    · have q := mod (rs.map (value · i),value t i)
        (List.mem_map.mpr ⟨i,List.mem_range.mpr il,rfl⟩)
      rw [dot_symm]
      exact q
    · have eq : rs.map (value · i)=List.replicate rs.length false := by
        apply List.map_eq_replicate_iff.mpr
        intro r hr
        have le : r.length≤i := by rw [h r hr]; omega
        simp [value,List.getElem?_eq_none le]
      have le : t.length≤i := by omega
      rw [eq,dot_right_zero]
      simp [value,List.getElem?_eq_none le]
  · intro z r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    change dot (rs.map (value · i)) w=value t i
    rw [dot_symm,←sum_value m w rs i,z]

def member (m : Nat) (rs : List Bits) (t : Bits) : Bool :=
  (Affine.solve rs.length (targetColumns m rs t)).isSome

def Span (m : Nat) (rs : List Bits) (t : Bits) : Prop :=
  ∃ w : Bits,w.length=rs.length ∧ sum m w rs=t

theorem member_exact {m : Nat} {rs : List Bits} {t : Bits}
    (h : Width m rs) (tl : t.length=m) : member m rs t=true ↔ Span m rs t := by
  unfold member
  cases e : Affine.solve rs.length (targetColumns m rs t) with
  | none =>
    simp
    rintro ⟨w,wl,eq⟩
    obtain ⟨b,hb⟩ := Affine.solve_complete (target_bounded m rs t) wl ((target_exact h tl w).mpr eq)
    rw [e] at hb
    contradiction
  | some w =>
    simp
    have a := Affine.solve_sound (target_bounded m rs t) e
    exact ⟨w,a.1,(target_exact h tl w).mp a.2⟩

theorem sum_add {m : Nat} {rs : List Bits} (h : Width m rs) (a b : Bits) :
    sum m (addBits a b) rs=addBits (sum m a rs) (sum m b rs) := by
  apply value_ext
  · rw [sum_length h,Affine.add_bits_length,sum_length h,sum_length h,Nat.max_self]
  · intro i
    rw [sum_value,value_xor,sum_value,sum_value,Affine.dot_add]

theorem sum_zero (m : Nat) (rs : List Bits) (k : Nat) :
    sum m (List.replicate k false) rs=List.replicate m false := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih => cases rs <;> simp [sum,List.replicate_succ,ih]

theorem add_zero_right (a : Bits) : addBits a (List.replicate a.length false)=a := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [addBits,List.replicate_succ,ih]

theorem xor_eq_zero_iff {a b : Bits} (h : a.length=b.length) :
    addBits a b=List.replicate a.length false ↔ a=b := by
  constructor
  · intro e
    have cancel := Affine.Fourier.xor_cancel_same h
    rw [e,h] at cancel
    have zeroLeft (b : Bits) : addBits (List.replicate b.length false) b=b := by
      induction b with
      | nil => rfl
      | cons c cs ih => simp [addBits,List.replicate_succ,ih]
    rw [zeroLeft] at cancel
    exact cancel.symm
  · rintro rfl
    exact xor_self_word a

theorem span_zero (m : Nat) (rs : List Bits) : Span m rs (List.replicate m false) :=
  ⟨List.replicate rs.length false,by simp,sum_zero m rs _⟩

theorem span_add {m : Nat} {rs : List Bits} {x y : Bits} (h : Width m rs)
    (hx : Span m rs x) (hy : Span m rs y) : Span m rs (addBits x y) := by
  obtain ⟨a,al,eq⟩ := hx
  obtain ⟨b,bl,eq'⟩ := hy
  refine ⟨addBits a b,by simp [Affine.add_bits_length,al,bl],?_⟩
  rw [sum_add h,eq,eq']

theorem span_cons_old {m : Nat} {rs : List Bits} {p t : Bits}
    (h : Span m rs t) : Span m (p::rs) t := by
  obtain ⟨w,wl,eq⟩ := h
  exact ⟨false::w,by simp [wl],eq⟩

theorem span_head {m : Nat} {p : Bits} {rs : List Bits} (hp : p.length=m) :
    Span m (p::rs) p := by
  refine ⟨true::List.replicate rs.length false,by simp,?_⟩
  change addBits p (sum m (List.replicate rs.length false) rs)=p
  rw [sum_zero,←hp,add_zero_right]

theorem span_generators {m : Nat} {rs : List Bits} (h : Width m rs) :
    ∀ r∈rs,Span m rs r := by
  induction rs with
  | nil => simp
  | cons p ps ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact span_head (h r (by simp))
    · exact span_cons_old (ih (fun x hx => h x (by simp [hx])) r hr)

theorem span_mono {m : Nat} {rs ts : List Bits} (ht : Width m ts)
    (inc : ∀ r∈rs,Span m ts r) {p : Bits} (hp : Span m rs p) : Span m ts p := by
  obtain ⟨w,wl,rfl⟩ := hp
  clear wl
  induction w generalizing rs with
  | nil => exact span_zero _ _
  | cons b bs ih =>
    cases rs with
    | nil => exact span_zero _ _
    | cons r rs =>
      have tail := ih (rs := rs) (fun r hr => inc r (by simp [hr]))
      cases b
      · exact tail
      · exact span_add ht (inc r (by simp)) tail

def Independent (m : Nat) (rs : List Bits) : Prop :=
  ∀ w : Bits,w.length=rs.length → sum m w rs=List.replicate m false →
    w=List.replicate rs.length false

theorem independent_nil (m : Nat) : Independent m [] := by
  intro w wl _
  exact List.length_eq_zero_iff.mp wl

theorem independent_cons {m : Nat} {rs : List Bits} {p : Bits}
    (h : Width m rs) (pl : p.length=m) (ind : Independent m rs)
    (no : ¬ Span m rs p) : Independent m (p::rs) := by
  intro w wl zero
  cases w with
  | nil => simp at wl
  | cons b bs =>
    have len : bs.length=rs.length := by simpa using wl
    cases b
    · have z := ind bs len zero
      simp [z,List.replicate_succ]
    · have eq : addBits p (sum m bs rs)=List.replicate p.length false := by simpa [sum,pl] using zero
      have eq' := (xor_eq_zero_iff (pl.trans (sum_length h bs).symm)).mp eq
      exact False.elim (no ⟨bs,len,eq'.symm⟩)

theorem independent_injective {m : Nat} {rs : List Bits} (h : Width m rs) (ind : Independent m rs)
    {a b : Bits} (al : a.length=rs.length) (bl : b.length=rs.length)
    (eq : sum m a rs=sum m b rs) : a=b := by
  have len : (addBits a b).length=rs.length := by simp [Affine.add_bits_length,al,bl]
  have z : sum m (addBits a b) rs=List.replicate m false := by
    rw [sum_add h,eq,xor_self_word,sum_length h]
  have q := ind _ len z
  rw [←al] at q
  exact (xor_eq_zero_iff (al.trans bl.symm)).mp q

theorem independent_bound {m : Nat} {rs : List Bits} (h : Width m rs) (ind : Independent m rs) :
    rs.length≤m := by
  have inj : (words rs.length).Pairwise fun a b => sum m a rs≠sum m b rs := by
    apply List.Pairwise.imp_of_mem (R := (·≠·)) ?_ (ParityProjection.words_nodup rs.length)
    intro a b ha hb ne eq
    exact ne (independent_injective h ind (ParityProjection.word_length ha) (ParityProjection.word_length hb) eq)
  have nd : ((words rs.length).map fun w => sum m w rs).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact inj
  have sub : (words rs.length).map (fun w => sum m w rs) ⊆ words m := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    simpa only [sum_length h v] using InterfaceTable.mem_words (sum m v rs)
  have l := nd.length_le_of_subset sub
  simp only [List.length_map,ParityProjection.words_length] at l
  exact Nat.le_of_not_gt (fun gt => (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) gt)) l)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
