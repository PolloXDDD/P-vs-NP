import PvsNP.AffineFourierPeriodOrdinaryBounds

/-! A proposed period space can be validated with one nonperiod
query per generator, not one per element of its span. This is a
certificate criterion for a supplied linear space, not a general
efficient discovery procedure. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem add_bits_assoc (a b c : Bits) :
    addBits (addBits a b) c=addBits a (addBits b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [addBits,ih,List.cons.injEq,and_true]
        cases x <;> cases y <;> cases z <;> rfl

theorem period_zero (n : Nat) (f : FormCNF) : SemanticPeriod n f (zeroWord n) := by
  refine ⟨by simp [zeroWord],fun a ha => ?_⟩
  rw [←ha,show addBits a (zeroWord a.length)=a from xor_zero_right a]

theorem period_add {n : Nat} {f : FormCNF} {s t : Bits}
    (hs : SemanticPeriod n f s) (ht : SemanticPeriod n f t) :
    SemanticPeriod n f (addBits s t) := by
  refine ⟨by rw [add_bits_length,hs.1,ht.1,Nat.max_self],fun a ha => ?_⟩
  rw [←add_bits_assoc,ht.2 _ (by rw [add_bits_length,ha,hs.1,Nat.max_self]),hs.2 a ha]

def spanWords (n : Nat) : List Bits → List Bits
  | [] => [zeroWord n]
  | k::ks => spanWords n ks++(spanWords n ks).map (addBits k)

theorem span_word_length {n : Nat} {ks : List Bits} (h : ∀ k∈ks,k.length=n)
    {v : Bits} (hv : v∈spanWords n ks) : v.length=n := by
  induction ks generalizing v with
  | nil =>
    have z : v=zeroWord n := by simpa [spanWords] using hv
    simp [z,zeroWord]
  | cons k ks ih =>
    have len : k.length=n := h k (by simp)
    have tail : ∀ k∈ks,k.length=n := fun k hk => h k (by simp [hk])
    rcases List.mem_append.mp hv with hv | hv
    · exact ih tail hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      rw [add_bits_length,len,ih tail hu,Nat.max_self]

theorem zero_mem_span (n : Nat) (ks : List Bits) : zeroWord n∈spanWords n ks := by
  induction ks with
  | nil => simp [spanWords]
  | cons k ks ih => exact List.mem_append_left _ ih

theorem generator_mem_span {n : Nat} {ks : List Bits} (h : ∀ k∈ks,k.length=n)
    {v : Bits} (hv : v∈ks) : v∈spanWords n ks := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨zeroWord n,zero_mem_span n ks,by rw [←h v (by simp),show addBits v (zeroWord v.length)=v from xor_zero_right v]⟩
    · exact List.mem_append_left _ (ih (fun k hk => h k (by simp [hk])) hv)

theorem span_period_iff {n : Nat} {f : FormCNF} {ks : List Bits}
    (fit : ∀ k∈ks,k.length=n) :
    (∀ v∈spanWords n ks,SemanticPeriod n f v) ↔ ∀ k∈ks,SemanticPeriod n f k := by
  constructor
  · intro h k hk
    exact h k (generator_mem_span fit hk)
  · intro h
    induction ks with
    | nil =>
      intro v hv
      have e : v=zeroWord n := by simpa [spanWords] using hv
      rw [e]
      exact period_zero n f
    | cons k ks ih =>
      have tail := ih (fun k hk => fit k (by simp [hk])) (fun k hk => h k (by simp [hk]))
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact tail v hv
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
        exact period_add (h k (by simp)) (tail u hu)

/-- The number of generated words grows as 2^m, counted with
multiplicity even when the supplied generators are dependent. -/
theorem span_words_length (n : Nat) (ks : List Bits) :
    (spanWords n ks).length=2^ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [spanWords,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

def generatorInstances (f : FormCNF) (ks : List Bits) : List FormCNF :=
  ks.map (fun k => periodInstance k f)

theorem generator_instance_count (f : FormCNF) (ks : List Bits) :
    (generatorInstances f ks).length=ks.length := by simp [generatorInstances]

theorem generator_instances_exact {n : Nat} {f : FormCNF} {ks : List Bits}
    (fit : ∀ k∈ks,k.length=n) :
    (∀ v∈spanWords n ks,SemanticPeriod n f v) ↔
      ∀ q∈generatorInstances f ks,∀ w : Bits,w.length=f.length+n → testForms q w=false := by
  rw [span_period_iff fit]
  constructor
  · intro h q hq w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
    cases e : testForms (periodInstance k f) w with
    | false => rfl
    | true => exact False.elim ((period_instance_sat (fit k hk)).mp ⟨w,hw,e⟩ (h k hk))
  · intro h k hk
    apply Classical.byContradiction
    intro no
    obtain ⟨w,hw,yes⟩ := (period_instance_sat (fit k hk)).mpr no
    have bad := h (periodInstance k f) (List.mem_map.mpr ⟨k,hk,rfl⟩) w hw
    rw [yes] at bad
    contradiction

end PvsNP.CNF.Affine.Fourier
