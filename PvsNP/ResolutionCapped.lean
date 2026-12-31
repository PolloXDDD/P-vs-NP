import PvsNP.ResolutionDAG
import PvsNP.BooleanRefutationCost

/-! A reference-only trace must not hide exponential intermediate
clause sizes. A unary supplied width cap gives a certificate checker
that rejects an oversized resolvent before continuing. The raw
resolvent of two capped parents has at most twice the cap. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

def FitsWidth (cap : Nat) (f : Formula) : Prop := ∀ c∈f,c.length≤cap

def widthOK (cap : Nat) (f : Formula) : Bool := f.all (fun c => c.length≤cap)

theorem width_ok_iff (cap : Nat) (f : Formula) : widthOK cap f=true ↔ FitsWidth cap f := by
  simp [widthOK,FitsWidth,List.all_eq_true]

def cappedStep (cap : Nat) (f : Formula) (s : Step) : Option Formula := do
  let g ← step f s
  if widthOK cap g then some g else none

def cappedRun (cap : Nat) : Formula → List Step → Option Formula
  | f,[] => some f
  | f,s::ss => (cappedStep cap f s).bind fun g => cappedRun cap g ss

def verifyCapped (cap : Nat) (f : Formula) (ss : List Step) : Bool :=
  widthOK cap f && match cappedRun cap f ss with
    | none => false
    | some g => g.any List.isEmpty

theorem capped_step_iff {cap : Nat} {f g : Formula} {s : Step} :
    cappedStep cap f s=some g ↔ step f s=some g ∧ FitsWidth cap g := by
  unfold cappedStep
  cases e : step f s with
  | none => simp
  | some t =>
    change (if widthOK cap t then some t else none)=some g ↔ some t=some g ∧ FitsWidth cap g
    cases w : widthOK cap t with
    | false =>
      simp
      intro eg
      subst g
      exact fun h => by rw [←width_ok_iff,w] at h; contradiction
    | true =>
      simp
      intro eg
      subst g
      exact (width_ok_iff _ _).mp w

theorem capped_run_original {cap : Nat} {f g : Formula} {ss : List Step}
    (h : cappedRun cap f ss=some g) : run f ss=some g := by
  induction ss generalizing f with
  | nil => exact h
  | cons s ss ih =>
    cases e : cappedStep cap f s with
    | none => simp [cappedRun,e] at h
    | some t =>
      have eq := capped_step_iff.mp e
      have h' : cappedRun cap t ss=some g := by simpa [cappedRun,e] using h
      simp [run,eq.1,ih h']

theorem capped_run_of_original {cap : Nat} {f g : Formula} {ss : List Step}
    (h : run f ss=some g) (fits : FitsWidth cap g) : cappedRun cap f ss=some g := by
  induction ss generalizing f with
  | nil => exact h
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some t =>
      have h' : run t ss=some g := by simpa [run,e] using h
      have fit : FitsWidth cap t := fun c hc => fits c (run_subset h' c hc)
      simp [cappedRun,capped_step_iff.mpr ⟨e,fit⟩,ih h']

theorem capped_sound {cap : Nat} {f : Formula} {ss : List Step}
    (h : verifyCapped cap f ss=true) : ¬Satisfiable f := by
  cases e : cappedRun cap f ss with
  | none => simp [verifyCapped,e] at h
  | some g =>
    have em : []∈g := by simpa [verifyCapped,e,List.any_eq_true,List.isEmpty_iff] using
      (Bool.and_eq_true_iff.mp h).2
    exact sound ((verify_iff f ss).mpr ⟨g,capped_run_original e,em⟩)

theorem max_width_fits (f : Formula) : FitsWidth (BooleanPolynomial.Refutation.width f) f := by
  induction f with
  | nil => simp [FitsWidth]
  | cons c cs ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih d hm) (Nat.le_max_right _ _)

theorem capped_complete {f : Formula} (h : ¬Satisfiable f) :
    ∃ cap ss,verifyCapped cap f ss=true := by
  obtain ⟨ss,ok⟩ := complete h
  obtain ⟨g,runok,em⟩ := (verify_iff _ _).mp ok
  let cap := BooleanPolynomial.Refutation.width g
  have fits : FitsWidth cap g := max_width_fits g
  have first : FitsWidth cap f := fun c hc => fits c (run_subset runok c hc)
  refine ⟨cap,ss,?_⟩
  simp [verifyCapped,(width_ok_iff cap f).mpr first,
    capped_run_of_original runok fits,List.any_eq_true,List.isEmpty_iff,em]

theorem capped_iff_unsat (f : Formula) :
    (∃ cap ss,verifyCapped cap f ss=true) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,_,h⟩ => capped_sound h,capped_complete⟩

theorem resolvent_length (x : Nat) (p n : Clause) :
    (VariableElimination.resolve x p n).length≤p.length+n.length :=
  by
    rw [VariableElimination.resolve,List.length_append]
    exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem raw_append_width {cap : Nat} {f g : Formula} {s : Step}
    (fits : FitsWidth cap f) (h : step f s=some g) :
    FitsWidth (2*cap) g := by
  obtain ⟨p,n,hp,hn,_,rfl⟩ := step_spec h
  intro c hc
  rcases List.mem_append.mp hc with hm|hm
  · have b := fits c hm
    omega
  · simp at hm
    subst c
    have e := resolvent_length s.pivot p n
    have a := fits p (List.mem_of_getElem? hp)
    have b := fits n (List.mem_of_getElem? hn)
    omega

end PvsNP.CNF.ResolutionProof
