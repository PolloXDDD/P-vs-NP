import PvsNP.ResolutionGenerate

/-! Size accounting for arbitrary compiled capped traces, not just
the wide-conflict family. The sum of the two factor lengths in
each gate is exactly the length of the new resolvent. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

theorem compile_step_factors {cap : Nat} {f t : Formula} {s : Step} {z : Gate}
    (h : compileStep f s=some (t,z)) (fit : FitsWidth cap t) :
    z.posFactor.length+z.negFactor.length≤cap := by
  have stepok : step f s=some t := by rw [←compile_step_projects,h]; rfl
  obtain ⟨p,n,hp,hn,hv,rfl⟩ := step_spec stepok
  have e : z=gateOf s p n := by
    simp [compileStep,hp,hn,hv] at h
    exact h.symm
  subst z
  have v := fit (VariableElimination.resolve s.pivot p n) (by simp)
  simp only [VariableElimination.resolve,List.length_append] at v
  simp only [gateOf]
  omega

theorem compile_factor_bound {cap : Nat} {f t : Formula} {ss : List Step} {gs : List Gate}
    (h : compile f ss=some (t,gs)) (fit : FitsWidth cap t) :
    factorLiterals gs≤cap*ss.length := by
  induction ss generalizing f gs with
  | nil =>
    simp [compile] at h
    obtain ⟨_,rfl⟩ := h
    simp [factorLiterals]
  | cons s ss ih =>
    cases e : compileStep f s with
    | none => simp [compile,e] at h
    | some r =>
      obtain ⟨g,z⟩ := r
      cases ec : compile g ss with
      | none => simp [compile,e,ec] at h
      | some r =>
        obtain ⟨u,zs⟩ := r
        simp [compile,e,ec] at h
        obtain ⟨rfl,rfl⟩ := h
        have runok : run g ss=some u := by rw [←compile_projects,ec]; rfl
        have gf : FitsWidth cap g := fun c hc => fit c (run_subset runok c hc)
        have head := compile_step_factors e gf
        have tail := ih ec
        rw [factorLiterals,List.length_cons,Nat.mul_succ]
        omega

theorem scan_charge_eq (f : Formula) : scanCharge f=f.length+literalCount f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanCharge,List.length_cons,literalCount,List.flatten_cons,List.length_append] at *
    omega

theorem scan_encoded_bound (f : Formula) : scanCharge f≤(formulaCode f).length := by
  rw [scan_charge_eq,formula_length]
  omega

theorem clause_count_encoded (f : Formula) : f.length≤(formulaCode f).length := by
  rw [formula_length]
  omega

/-- Express the structural charge solely in encoded CNF size and
proof word size. The theorem does not treat parsing a CNF or Turing
machine execution as a zero-cost operation. -/
theorem word_charge_encoded (f : Formula) (w : Bits) :
    wordCharge f w≤2*w.length+1+(formulaCode f).length+
      w.length*((w.length+4)*((formulaCode f).length+w.length)+10*w.length+3)+
      (formulaCode f).length+w.length := by
  have a := word_charge_bound f w
  have b := scan_encoded_bound f
  have c := clause_count_encoded f
  have d := Nat.mul_le_mul_left (w.length+4) (Nat.add_le_add_right c w.length)
  have e := Nat.mul_le_mul_left w.length (Nat.add_le_add_right (Nat.add_le_add_right d (10*w.length)) 3)
  omega

end PvsNP.CNF.ResolutionProof
