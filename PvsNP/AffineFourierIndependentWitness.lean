import PvsNP.AffineFourierIndependent

/-! Independent subproblems can combine separately chosen witnesses
with a single linear-system solve. No SAT search across the cut is
needed to reconstruct an original-coordinate model. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def observations (f : FormCNF) (a : Bits) : System :=
  (homogeneous f).map fun r => (r.1,dot r.1 a)

theorem observations_model (f : FormCNF) (a : Bits) :
    Model (observations f a) a := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  rfl

theorem observations_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) (a : Bits) :
    Bounded n (observations f a) := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  exact homogeneous_bounded hf u hu

theorem observations_same {f : FormCNF} {a b : Bits} (h : Model (observations f a) b) :
    testForms f b=testForms f a := by
  have eq : ∀ c∈f,∀ l∈c,evalForm l.1 b=evalForm l.1 a := by
    intro c hc l hl
    have m : (l.1.1,false)∈homogeneous f :=
      List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
    have q := h (l.1.1,dot l.1.1 a) (List.mem_map.mpr ⟨_,m,rfl⟩)
    change dot l.1.1 b=dot l.1.1 a at q
    simp [evalForm,q]
  apply Bool.eq_iff_iff.mpr
  simp only [testForms,List.all_eq_true]
  constructor <;> intro hb c hc <;> apply List.any_eq_true.mpr
  · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (hb c hc)
    exact ⟨l,hl,eq c hc l hl ▸ yes⟩
  · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (hb c hc)
    exact ⟨l,hl,(eq c hc l hl).symm ▸ yes⟩

theorem observation_homogeneous (f : FormCNF) (a : Bits) :
    homogeneous (restrictionClauses (observations f a))=homogeneous f := by
  have e : ∀ r∈homogeneous f,r.2=false := by
    intro r hr
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    rfl
  have q : ∀ rs : System,homogeneous (restrictionClauses rs)=rs.map (fun r => (r.1,false)) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change (r.1,false)::homogeneous (restrictionClauses rs)=(r.1,false)::rs.map (fun r => (r.1,false))
      rw [ih]
  rw [q,observations,List.map_map]
  have q2 : ∀ rs : System,(∀ r∈rs,r.2=false) →
      rs.map (fun r => (r.1,false))=rs := by
    intro rs hh
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have v := hh r (by simp)
      obtain ⟨cs,b⟩ := r
      change b=false at v
      subst b
      simp [ih (fun x hx => hh x (by simp [hx]))]
  exact q2 _ e

theorem observed_rank (n : Nat) (f g : FormCNF) (a b : Bits) :
    cutRank n [] (restrictionClauses (observations f a)) (restrictionClauses (observations g b))=
      cutRank n [] f g := by
  simp [cutRank,cutBoundary,prefixKernel,prefixRows,suffixKernel,observation_homogeneous]

theorem positive_count_of_word {n : Nat} {f : FormCNF} {a : Bits}
    (hf : FormBounded n f) (len : a.length=n) (h : testForms f a=true) :
    0<countForms n [] f := by
  rw [count_forms_exact (by intro r h; contradiction) hf]
  have mem : a∈accepted n [] f := List.mem_filter.mpr
    ⟨by rw [←len]; exact InterfaceTable.mem_words a,by simp [systemTest,h]⟩
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem mem)

def mergeWitness (n : Nat) (f g : FormCNF) (a b : Bits) : Option Bits :=
  (buildPlan n (observations f a++observations g b)).map fun p =>
    p.run (List.replicate p.freeCount false)

theorem merge_witness_valid {n : Nat} {f g : FormCNF} {a b w : Bits}
    (hf : FormBounded n f) (hg : FormBounded n g) (e : mergeWitness n f g a b=some w) :
    w.length=n ∧ testForms f w=testForms f a ∧ testForms g w=testForms g b := by
  have hb := bounded_append (observations_bounded hf a) (observations_bounded hg b)
  unfold mergeWitness at e
  cases ep : buildPlan n (observations f a++observations g b) with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    subst w
    have ⟨len,m⟩ := plan_sound hb ep
    obtain ⟨h1,h2⟩ := model_append.mp (m (List.replicate p.freeCount false))
    exact ⟨(p.run_length _).trans len,observations_same h1,observations_same h2⟩

theorem merge_witness_exists {n : Nat} {f g : FormCNF} {a b : Bits}
    (hf : FormBounded n f) (hg : FormBounded n g) (rank : cutRank n [] f g=0)
    (la : a.length=n) (lb : b.length=n) : ∃ w,mergeWitness n f g a b=some w := by
  let r := restrictionClauses (observations f a)
  let s := restrictionClauses (observations g b)
  have hr := restrictions_bounded (observations_bounded hf a)
  have hs := restrictions_bounded (observations_bounded hg b)
  have ha : testForms r a=true := by rw [restrictions_exact]; exact (system_test_exact _ _).mpr (observations_model f a)
  have hb : testForms s b=true := by rw [restrictions_exact]; exact (system_test_exact _ _).mpr (observations_model g b)
  have pa := positive_count_of_word hr la ha
  have pb := positive_count_of_word hs lb hb
  have ep := independent_count_product hr hs ((observed_rank n f g a b).trans rank)
  change (2:Nat)^n*countForms n [] (r++s)=countForms n [] r*countForms n [] s at ep
  have pos : 0<countForms n [] (r++s) := by
    by_cases z : countForms n [] (r++s)=0
    · rw [z,Nat.mul_zero] at ep
      exact False.elim ((Nat.ne_of_gt (Nat.mul_pos pa pb)) ep.symm)
    · omega
  rw [count_forms_exact (by intro r h; contradiction) (bounded_cat hr hs)] at pos
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨ww,ok⟩ := List.mem_filter.mp hw
  have wl := ParityProjection.word_length ww
  simp only [systemTest,List.all_nil,Bool.true_and] at ok
  rw [test_forms_append] at ok
  have h := Bool.and_eq_true_iff.mp ok
  have h1 := h.1
  have h2 := h.2
  rw [restrictions_exact] at h1 h2
  have m : Model (observations f a++observations g b) w :=
    model_append.mpr ⟨(system_test_exact _ _).mp h1,(system_test_exact _ _).mp h2⟩
  obtain ⟨p,v,e,_,_⟩ := plan_complete (bounded_append (observations_bounded hf a) (observations_bounded hg b)) wl m
  exact ⟨p.run (List.replicate p.freeCount false),by simp [mergeWitness,e]⟩

end PvsNP.CNF.Affine.Fourier
