import PvsNP.BooleanClosureSpan

/-! Saturate an independent degree-capped row space under all literal
multipliers. Each strictly changing round increases its dimension;
the number of rounds is bounded by the finite degree basis size. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

def vectors (n d : Nat) (ps : List Poly) : List Bits := ps.map (coefficients (basis n d))

def InSpan (n d : Nat) (ps : List Poly) (p : Poly) : Prop :=
  Span (basis n d).length (vectors n d ps) (coefficients (basis n d) p)

def BasisOK (n d : Nat) (ps : List Poly) : Prop :=
  (∀ p∈ps,degreeOK n d p=true) ∧ Independent (basis n d).length (vectors n d ps)

theorem vectors_width (n d : Nat) (ps : List Poly) : Width (basis n d).length (vectors n d ps) := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  simp [coefficients]

theorem basis_count_bound {n d : Nat} {ps : List Poly} (h : BasisOK n d ps) :
    ps.length≤(basis n d).length := by
  simpa [vectors] using independent_bound (vectors_width n d ps) h.2

theorem empty_basis (n d : Nat) : BasisOK n d [] := ⟨by simp,independent_nil _⟩

theorem generator_in_span {n d : Nat} {ps : List Poly} {p : Poly} (h : p∈ps) : InSpan n d ps p :=
  span_generators (vectors_width n d ps) _ (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem in_span_mono {n d : Nat} {ps qs : List Poly} (inc : ∀ p∈ps,InSpan n d qs p)
    {p : Poly} (h : InSpan n d ps p) : InSpan n d qs p := by
  apply span_mono (vectors_width n d qs) ?_ h
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact inc q hq

theorem in_span_combo {n d : Nat} {ps : List Poly} {w : Bits}
    (wl : w.length=ps.length) : InSpan n d ps (combo w ps) := by
  exact ⟨w,by simpa [vectors] using wl,(combo_coefficients _ ps w).symm⟩

theorem in_span_equiv {n d : Nat} {ps : List Poly} {p q : Poly}
    (hp : Fits n p) (hq : Fits n q) (e : Equivalent n p q) :
    InSpan n d ps p ↔ InSpan n d ps q := by
  have eq : coefficients (basis n d) p=coefficients (basis n d) q := by
    unfold coefficients
    apply List.map_congr_left
    intro s hs
    exact equivalent_coeff hp hq e s (low_len n d s hs)
  unfold InSpan
  rw [eq]

def insert (n d : Nat) (ps : List Poly) (p : Poly) : List Poly :=
  if member (basis n d).length (vectors n d ps) (coefficients (basis n d) p) then ps else p::ps

theorem insert_spec {n d : Nat} {ps : List Poly} {p : Poly}
    (h : BasisOK n d ps) (cap : degreeOK n d p=true) :
    BasisOK n d (insert n d ps p) ∧
      ps⊆insert n d ps p ∧ InSpan n d (insert n d ps p) p ∧
      (insert n d ps p).length≥ps.length := by
  have e := member_exact (vectors_width n d ps) (coefficient_length (basis n d) p)
  unfold insert
  split
  next yes => exact ⟨h,fun _ hz => hz,e.mp yes,Nat.le_refl _⟩
  next no =>
    have absent : ¬ InSpan n d ps p := fun a => no (e.mpr a)
    refine ⟨⟨?_,?_⟩,?_,generator_in_span (by simp),by simp⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact cap
      · exact h.1 q hq
    · exact independent_cons (vectors_width n d ps) (coefficient_length (basis n d) p) h.2 absent
    · intro q hq
      exact List.mem_cons.mpr (Or.inr hq)

theorem insert_same_length {n d : Nat} {ps : List Poly} {p : Poly}
    (h : (insert n d ps p).length=ps.length) : insert n d ps p=ps := by
  unfold insert at *
  split at h <;> simp_all

def extend (n d : Nat) : List Poly → List Poly → List Poly
  | ps,[] => ps
  | ps,p::qs => extend n d (insert n d ps p) qs

theorem extend_spec {n d : Nat} {ps qs : List Poly}
    (h : BasisOK n d ps) (cap : ∀ p∈qs,degreeOK n d p=true) :
    BasisOK n d (extend n d ps qs) ∧
      ps⊆extend n d ps qs ∧
      (∀ p∈qs,InSpan n d (extend n d ps qs) p) ∧
      (extend n d ps qs).length≥ps.length := by
  induction qs generalizing ps with
  | nil => exact ⟨h,fun _ hz => hz,by simp,Nat.le_refl _⟩
  | cons p qs ih =>
    have ins := insert_spec h (cap p (by simp))
    have ext := ih ins.1 (fun q hq => cap q (by simp [hq]))
    refine ⟨ext.1,fun q hq => ext.2.1 (ins.2.1 hq),?_,Nat.le_trans ins.2.2.2 ext.2.2.2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact in_span_mono (fun t ht => generator_in_span (ext.2.1 ht)) ins.2.2.1
    · exact ext.2.2.1 q hq

theorem extend_same_length {n d : Nat} {ps qs : List Poly} (h : BasisOK n d ps)
    (cap : ∀ p∈qs,degreeOK n d p=true)
    (len : (extend n d ps qs).length=ps.length) : extend n d ps qs=ps := by
  induction qs generalizing ps with
  | nil => rfl
  | cons p qs ih =>
    have ins := insert_spec h (cap p (by simp))
    have tail : ∀ q∈qs,degreeOK n d q=true := fun q hq => cap q (by simp [hq])
    have ext := extend_spec ins.1 tail
    have eq : (insert n d ps p).length=ps.length := by
      change (extend n d (insert n d ps p) qs).length=ps.length at len
      have a := ins.2.2.2
      have b := ext.2.2.2
      omega
    have e := insert_same_length eq
    simp only [extend] at len ⊢
    rw [ih ins.1 tail (len.trans eq.symm),e]

def literals (n : Nat) : List Literal :=
  (List.range n).flatMap fun i => [⟨i,false⟩,⟨i,true⟩]

theorem literal_mem {n : Nat} {l : Literal} (h : l.index<n) : l∈literals n := by
  apply List.mem_flatMap.mpr
  refine ⟨l.index,List.mem_range.mpr h,?_⟩
  cases l with
  | mk i b => cases b <;> simp

def candidates (n d : Nat) (ps : List Poly) : List Poly :=
  (literals n).flatMap (consequences n d ps)

def round (n d : Nat) (ps : List Poly) : List Poly := extend n d ps (candidates n d ps)

theorem candidates_cap {n d : Nat} {ps : List Poly} (h : BasisOK n d ps) :
    ∀ p∈candidates n d ps,degreeOK n d p=true := by
  intro p hp
  obtain ⟨l,_,hm⟩ := List.mem_flatMap.mp hp
  exact consequence_cap h.1 p hm

theorem round_spec {n d : Nat} {ps : List Poly} (h : BasisOK n d ps) :
    BasisOK n d (round n d ps) ∧ ps⊆round n d ps ∧
      (∀ p∈candidates n d ps,InSpan n d (round n d ps) p) ∧
      (round n d ps).length≥ps.length :=
  extend_spec h (candidates_cap h)

def saturate (n d : Nat) : Nat → List Poly → List Poly
  | 0,ps => ps
  | k+1,ps =>
    let qs := round n d ps
    if qs.length=ps.length then ps else saturate n d k qs

theorem saturate_exact {n d k : Nat} {ps : List Poly} (h : BasisOK n d ps)
    (fuel : (basis n d).length+1≤k+ps.length) :
    BasisOK n d (saturate n d k ps) ∧ ps⊆saturate n d k ps ∧
      round n d (saturate n d k ps)=saturate n d k ps := by
  induction k generalizing ps with
  | zero =>
    have b := basis_count_bound h
    omega
  | succ k ih =>
    have r := round_spec h
    change BasisOK n d (if (round n d ps).length=ps.length then ps else saturate n d k (round n d ps)) ∧
      ps⊆(if (round n d ps).length=ps.length then ps else saturate n d k (round n d ps)) ∧
      round n d (if (round n d ps).length=ps.length then ps else saturate n d k (round n d ps))=
        (if (round n d ps).length=ps.length then ps else saturate n d k (round n d ps))
    split
    next eq =>
      exact ⟨h,fun _ hz => hz,extend_same_length h (candidates_cap h) eq⟩
    next ne =>
      have more := r.2.2.2
      have step := ih r.1 (by omega)
      exact ⟨step.1,fun _ hm => step.2.1 (r.2.1 hm),step.2.2⟩

theorem fixed_consequences {n d : Nat} {ps : List Poly} (h : BasisOK n d ps)
    (fixed : round n d ps=ps) {l : Literal} (hl : l.index<n) :
    ∀ q∈consequences n d ps l,InSpan n d ps q := by
  intro q hq
  have inc := (round_spec h).2.2.1 q
    (List.mem_flatMap.mpr ⟨l,literal_mem hl,hq⟩)
  simpa [fixed] using inc

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
