import PvsNP.AffineFourierMass

/-! Construct suffix kernels once from right to left. Each extension
uses the already normalized tail and the new clause's homogeneous
rows. Canonical equality certifies the same pruning predicate. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient)

def extendKernel (n : Nat) (c : List FormLiteral) (k : Option Space) : Option Space :=
  match k with
  | none => none
  | some s => intersect n s (homogeneous [c])

def kernelStack (n : Nat) : FormCNF → Option Space × List (Option Space)
  | [] => (suffixKernel n [],[])
  | c::f =>
    let (k,ks) := kernelStack n f
    (extendKernel n c k,k::ks)

theorem stack_head {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    ∃ p,(kernelStack n f).1=some p ∧ p.Valid n ∧ Equiv n p.basis (homogeneous f) := by
  induction f with
  | nil => exact suffix_exists hf
  | cons c f ih =>
    have hc : FormBounded n [c] := fun d hd l hl => hf d (by simp_all) l hl
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    obtain ⟨s,es,vs,eqs⟩ := ih ht
    let z := List.replicate n false
    have len : z.length=n := by simp [z]
    have zero : ∀ g : FormCNF,Model (homogeneous g) z := by
      intro g r hr
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
      exact dot_right_zero _ _
    have h := (eqs z len).mpr (zero f)
    obtain ⟨p,ep,_⟩ := intersect_model_exact vs (homogeneous_bounded hc) len h (zero [c])
    refine ⟨p,?_,intersect_valid vs (homogeneous_bounded hc) ep,?_⟩
    · change extendKernel n c (kernelStack n f).1=some p
      rw [es]
      exact ep
    · intro a al
      rw [intersection_model vs (homogeneous_bounded hc) ep a al,eqs a al]
      have hcons : homogeneous (c::f)=homogeneous [c]++homogeneous f := by simp [homogeneous]
      rw [hcons]
      constructor
      · rintro ⟨mf,mc⟩ r hr
        exact (List.mem_append.mp hr).elim (mc r) (mf r)
      · intro m
        exact ⟨fun r hr => m r (List.mem_append_right _ hr),fun r hr => m r (List.mem_append_left _ hr)⟩

theorem stack_same {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    keep (kernelStack n f).1=keep (suffixKernel n f) := by
  obtain ⟨p,ep,hp,eqp⟩ := stack_head hf
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists hf
  have ev : Equiv n p.basis q.basis := fun a len => (eqp a len).trans (eqq a len).symm
  have k := (canonical_iff hp.1 hq.1).mpr ev
  rw [hp.2,hq.2] at k
  have same := Option.some.inj k
  rw [ep,eq]
  funext a
  change impliedRow p (a,false)=impliedRow q (a,false)
  unfold impliedRow rowForm
  rw [same]

def cachedScan (n : Nat) : FormCNF → List (Option Space) → Poly → Poly
  | c::f,k::ks,p => cachedScan n f ks (prune (keep k) (mul p (clauseNumerator n c)))
  | _,_,p => p

theorem stack_scan {n : Nat} {f : FormCNF} (hf : FormBounded n f) (p : Poly) :
    cachedScan n f (kernelStack n f).2 p=projected n f p := by
  induction f generalizing p with
  | nil => rfl
  | cons c f ih =>
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    change cachedScan n f (kernelStack n f).2
      (prune (keep (kernelStack n f).1) (mul p (clauseNumerator n c)))=_
    rw [stack_same ht,ih ht]
    rfl

def cachedZero (n : Nat) (rs : System) (f : FormCNF) : Int :=
  let (k,ks) := kernelStack n f
  coefficient (List.replicate n false)
    (cachedScan n f ks (prune (keep k) (rowProduct n rs)))

theorem cached_zero_exact {n : Nat} {rs : System} {f : FormCNF}
    (hf : FormBounded n f) : cachedZero n rs f=projectedZero n rs f := by
  change coefficient (List.replicate n false)
    (cachedScan n f (kernelStack n f).2 (prune (keep (kernelStack n f).1) (rowProduct n rs)))=_
  rw [stack_same hf,stack_scan hf]
  rfl

def cachedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  ((2:Int)^n*cachedZero n rs f)/((2:Int)^(rs.length+degree f))

theorem cached_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    cachedCount n rs f=Int.ofNat (countForms n rs f) := by
  unfold cachedCount
  rw [cached_zero_exact hf]
  exact projected_count_exact hr hf

theorem stack_length (n : Nat) (f : FormCNF) : (kernelStack n f).2.length=f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change (kernelStack n f).2.length+1=f.length+1
    rw [ih]


def cachedTrace (n : Nat) : FormCNF → List (Option Space) → Poly → List Poly
  | c::f,k::ks,p => p::cachedTrace n f ks (prune (keep k) (mul p (clauseNumerator n c)))
  | _,_,p => [p]

theorem stack_trace {n : Nat} {f : FormCNF} (hf : FormBounded n f) (p : Poly) :
    cachedTrace n f (kernelStack n f).2 p=trace n f p := by
  induction f generalizing p with
  | nil => rfl
  | cons c f ih =>
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    change p::cachedTrace n f (kernelStack n f).2
      (prune (keep (kernelStack n f).1) (mul p (clauseNumerator n c)))=_
    rw [stack_same ht,ih ht]
    rfl

def cachedInputTrace (n : Nat) (rs : System) (f : FormCNF) : List Poly :=
  let (k,ks) := kernelStack n f
  cachedTrace n f ks (prune (keep k) (rowProduct n rs))

theorem cached_input_trace_exact {n : Nat} {rs : System} {f : FormCNF}
    (hf : FormBounded n f) : cachedInputTrace n rs f=trace n f (startState n rs f) := by
  change cachedTrace n f (kernelStack n f).2
    (prune (keep (kernelStack n f).1) (rowProduct n rs))=_
  rw [stack_same hf,stack_trace hf]
  rfl

end PvsNP.CNF.Affine.Fourier
