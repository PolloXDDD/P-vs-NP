import PvsNP.ResolutionProof

/-! Completeness of the numbered checker follows from the existing
exact variable-elimination theorem. The proof establishes existence,
not a polynomial size bound or a polynomial search algorithm. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (resolve eliminate eliminateMany)

inductive Derivable (f : Formula) : Clause → Prop
  | input {c : Clause} : c∈f → Derivable f c
  | resolution {x : Nat} {p n : Clause} :
      Derivable f p → Derivable f n → valid x p n=true → Derivable f (resolve x p n)

theorem derive_numbered {f : Formula} {c : Clause} (h : Derivable f c) :
    ∀ g : Formula, (∀ d∈f,d∈g) → ∃ ss t,run g ss=some t ∧ c∈t := by
  induction h with
  | input hc =>
    intro g inc
    exact ⟨[],g,rfl,inc _ hc⟩
  | @resolution x p n hp hn hv ihp ihn =>
    intro g inc
    obtain ⟨ps,u,pu,pm⟩ := ihp g inc
    obtain ⟨ns,v,nv,nm⟩ := ihn u (fun c hc => run_subset pu c (inc c hc))
    have pm' := run_subset nv p pm
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem pm'
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem nm
    let s : Step := ⟨x,i,j⟩
    have st : step v s=some (v++[resolve x p n]) := by
      simp [step,s,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ei,ej,hv]
    refine ⟨ps++ns++[s],v++[resolve x p n],?_,by simp⟩
    rw [run_append,run_append,pu]
    simp [run,nv,st]

theorem eliminate_derivable {f g : Formula} (x : Nat)
    (h : ∀ c∈g,Derivable f c) : ∀ c∈eliminate x g,Derivable f c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c ((VariableElimination.mem_untouched x g c).mp hc).1
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    obtain ⟨pf,pt,pfalse⟩ := (VariableElimination.mem_positive x g p).mp hp
    obtain ⟨nf,nt,nfalse⟩ := (VariableElimination.mem_negative x g n).mp hn
    exact Derivable.resolution (h p pf) (h n nf) ((valid_iff x p n).mpr ⟨pt,pfalse,nt,nfalse⟩)

theorem eliminateMany_derivable (f : Formula) (xs : List Nat) :
    ∀ c∈eliminateMany xs f,Derivable f c := by
  induction xs with
  | nil => exact fun _ hc => Derivable.input hc
  | cons x xs ih => exact eliminate_derivable x ih

theorem eliminateMany_origin (xs : List Nat) (f : Formula) (c : Clause)
    (hc : c∈eliminateMany xs f) (l : Literal) (hl : l∈c) :
    ∃ d∈f,l∈d := by
  induction xs generalizing c with
  | nil => exact ⟨c,hc,hl⟩
  | cons x xs ih =>
    obtain ⟨d,hd,hm⟩ := VariableElimination.eliminate_literal_origin x _ c hc l hl
    exact ih d hd hm

theorem eliminateMany_sat (xs : List Nat) (f : Formula) :
    Satisfiable (eliminateMany xs f) ↔ Satisfiable f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (VariableElimination.eliminate_sat x _).trans ih

theorem all_variables_eliminated (f : Formula) (c : Clause)
    (hc : c∈eliminateMany (List.range (formulaCode f).length) f) : c=[] := by
  cases c with
  | nil => rfl
  | cons l ls =>
    have hl : l∈l::ls := by simp
    obtain ⟨d,hd,hm⟩ := eliminateMany_origin _ f _ hc l hl
    have lt := lit_lt_formula hd hm
    exact False.elim (VariableElimination.eliminateMany_absent _ f _ hc l hl (List.mem_range.mpr lt))

theorem empty_derivable {f : Formula} (h : ¬Satisfiable f) : Derivable f [] := by
  let xs := List.range (formulaCode f).length
  have nonempty : eliminateMany xs f≠[] := by
    intro e
    apply h
    apply (eliminateMany_sat xs f).mp
    rw [e]
    exact ⟨fun _ => false,by simp⟩
  cases er : eliminateMany xs f with
  | nil => exact False.elim (nonempty er)
  | cons c cs =>
    have hc : c∈eliminateMany xs f := by simp [er]
    have e := all_variables_eliminated f c hc
    rw [←e]
    exact eliminateMany_derivable f xs c hc

theorem complete {f : Formula} (h : ¬Satisfiable f) : ∃ ss,verify f ss=true := by
  obtain ⟨ss,t,ok,mem⟩ := derive_numbered (empty_derivable h) f (fun _ hc => hc)
  exact ⟨ss,(verify_iff f ss).mpr ⟨t,ok,mem⟩⟩

theorem exists_iff_unsat (f : Formula) : (∃ ss,verify f ss=true) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,h⟩ => sound h,complete⟩

end PvsNP.CNF.ResolutionProof
