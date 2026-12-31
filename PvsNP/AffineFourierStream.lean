import PvsNP.AffineFourierWide

/-! Treat affine restriction rows as unit clauses so that a large
restriction system is streamed and pruned as well. The original
initial rowProduct need not be materialized. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def restrictionClauses (rs : System) : FormCNF :=
  rs.map fun r => [((r.1,false),r.2)]

theorem restrictions_bounded {n : Nat} {rs : System} (hr : Bounded n rs) :
    FormBounded n (restrictionClauses rs) := by
  intro c hc l hl
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hc
  have e : l=((r.1,false),r.2) := by simpa using hl
  subst l
  exact hr r hm

theorem restrictions_exact (rs : System) (a : Bits) :
    testForms (restrictionClauses rs) a=systemTest rs a := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ((evalForm (r.1,false) a==r.2 || false) && testForms (restrictionClauses rs) a)=_
    rw [ih,Union.Triple.cons_test]
    simp [evalForm,rowTest]

theorem restrictions_degree (rs : System) : degree (restrictionClauses rs)=rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change 1+degree (restrictionClauses rs)=rs.length+1
    omega

theorem restrictions_count {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    countForms n [] (restrictionClauses rs++f)=countForms n rs f := by
  have hb : FormBounded n (restrictionClauses rs++f) := fun c hc =>
    (List.mem_append.mp hc).elim (restrictions_bounded hr c) (hf c)
  rw [count_forms_exact (by intro r h; contradiction) hb,count_forms_exact hr hf]
  apply congrArg List.length
  unfold accepted
  apply List.filter_congr
  intro a _
  simp only [systemTest,List.all_nil,Bool.true_and,testForms,List.all_append]
  change (testForms (restrictionClauses rs) a && testForms f a)=_
  rw [restrictions_exact]
  rfl

def streamCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  cachedCount n [] (restrictionClauses rs++f)

theorem stream_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    streamCount n rs f=Int.ofNat (countForms n rs f) := by
  have hb : FormBounded n (restrictionClauses rs++f) := fun c hc =>
    (List.mem_append.mp hc).elim (restrictions_bounded hr c) (hf c)
  unfold streamCount
  rw [cached_count_exact (by intro r h; contradiction) hb,restrictions_count hr hf]

end PvsNP.CNF.Affine.Fourier
