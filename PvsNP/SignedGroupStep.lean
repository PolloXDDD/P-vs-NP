import PvsNP.SignedHistogram

/-! A signed transform on dynamically merged row histograms. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def stepGroup (b : Bool) (g : Group) : Group :=
  (cutRow g.1,if b then g.2.restrict (g.1.1.headD false) (g.1.2.headD false) else g.2)

def groupStep (b : Bool) (gs : Groups) : Groups :=
  mergeGroups (gs.map (stepGroup b))

theorem group_value_step {m : Nat} {g : Group}
    (r : g.1.1.length=m+1 ∧ g.1.2.length=m+1) (b : Bool) (s : Bits) :
    groupValue g (b::s)=groupValue (stepGroup b g) s := by
  obtain ⟨⟨xs,ys⟩,h⟩ := g
  cases xs with
  | nil => simp at r
  | cons x xs =>
    cases ys with
    | nil => simp at r
    | cons y ys =>
      cases b
      · simp [groupValue,stepGroup,cutRow,disjoint]
      · change h.value (indicator (!(x && true) && disjoint xs s))
          (indicator (!(y && true) && disjoint ys s))=
          (h.restrict x y).value (indicator (disjoint xs s)) (indicator (disjoint ys s))
        rw [hist_restrict_value]
        simp

theorem group_event_step {m : Nat} {gs : Groups} (r : GroupRect (m+1) gs)
    (b : Bool) (s : Bits) :
    groupEvent gs (b::s)=groupEvent (groupStep b gs) s := by
  rw [groupStep,merge_group_value]
  unfold groupEvent
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  exact group_value_step (r g hg) b s

theorem group_step_rect {m : Nat} {gs : Groups} (r : GroupRect (m+1) gs) (b : Bool) :
    GroupRect m (groupStep b gs) := by
  apply merge_group_rect
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have h := r a ha
  simp only [stepGroup,cutRow,List.length_tail,h]
  omega

def groupWeight (gs : Groups) : Int :=
  (gs.map fun g => g.2.value 1 1).prod

theorem group_zero_event {gs : Groups} (r : GroupRect 0 gs) :
    groupEvent gs []=groupWeight gs := by
  unfold groupEvent groupWeight
  congr 1
  apply List.map_congr_left
  intro g hg
  have h := r g hg
  have a : g.1.1=[] := List.length_eq_zero_iff.mp h.1
  have b : g.1.2=[] := List.length_eq_zero_iff.mp h.2
  simp [groupValue,a,b,disjoint,indicator]

def groupBlocked (gs : Groups) : Bool :=
  gs.any (fun g => g.2.empty>0)

theorem group_blocked_zero {gs : Groups} (h : groupBlocked gs=true) (s : Bits) :
    groupEvent gs s=0 := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    simp only [groupBlocked,List.any_cons,Bool.or_eq_true] at h
    change groupValue g s*groupEvent gs s=0
    rcases h with h | h
    · have pos : 0<g.2.empty := by simpa using h
      have z : (0:Int)^g.2.empty=0 := Int.zero_pow (by omega)
      simp [groupValue,Histogram.value,z]
    · rw [ih h,Int.mul_zero]

def groupSigned (m : Nat) (gs : Groups) : Int := signed m (groupEvent gs)

theorem group_signed_step {m : Nat} {gs : Groups} (h : GroupRect (m+1) gs) :
    groupSigned (m+1) gs=
      groupSigned m (groupStep false gs)-groupSigned m (groupStep true gs) := by
  unfold groupSigned
  simp only [signed]
  rw [signed_congr m (fun s _ => group_event_step h false s),
    signed_congr m (fun s _ => group_event_step h true s)]

theorem group_signed_zero {gs : Groups} (h : GroupRect 0 gs) :
    groupSigned 0 gs=groupWeight gs := group_zero_event h

theorem group_signed_blocked (m : Nat) {gs : Groups} (h : groupBlocked gs=true) :
    groupSigned m gs=0 := by
  unfold groupSigned
  rw [signed_congr m (fun s _ => group_blocked_zero h s),signed_zero]

theorem group_signed_rows (m : Nat) (rs : List Row) (ds : List Domain) :
    groupSigned m (groupRows rs ds)=signed m (weightedEvent rs ds) :=
  signed_congr m (fun s _ => group_rows_exact rs ds s)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
