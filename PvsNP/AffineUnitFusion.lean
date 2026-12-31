import PvsNP.AffineFusionBounds

/-! The signed fusion alone is sufficient to avoid the exponential
unit-clause expansion. Direct cut emission is not required for this
structural result. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

theorem nonconstant_cut {n : Nat} {s : Space} {r : Row}
    (hs : s.Valid n) (hr : r.1.length≤n)
    (hi : impliedRow s r=false) (hf : refutedRow s r=false) :
    ∃ p q,intersect n s [r]=some p ∧ intersect n s [complementRow r]=some q ∧
      s.key.free=p.key.free+1 ∧ p.key.free=q.key.free := by
  have yes : ∃ a : Bits,a.length=n ∧ Model s.basis a ∧ Holds r a := by
    apply Classical.byContradiction
    intro no
    have e := (refuted_row_iff hs).mpr (fun a len m h => no ⟨a,len,m,h⟩)
    rw [hf] at e
    contradiction
  have no : ∃ a : Bits,a.length=n ∧ Model s.basis a ∧ ¬ Holds r a := by
    apply Classical.byContradiction
    intro bad
    have e := (implied_row_iff hs).mpr (fun a len m => by
      apply Classical.byContradiction
      intro h
      exact bad ⟨a,len,m,h⟩)
    rw [hi] at e
    contradiction
  obtain ⟨a,al,ma,ha⟩ := yes
  obtain ⟨b,bl,mb,hb⟩ := no
  obtain ⟨p,ep,mp⟩ := intersect_model_exact hs (singleton_bounded hr) al ma (singleton_model ha)
  obtain ⟨q,eq,mq⟩ := intersect_model_exact hs (complement_bounded hr) bl mb
    (singleton_model ((complement_holds r b).mpr hb))
  exact ⟨p,q,ep,eq,cut_dimensions hs hr ep eq⟩

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine.Frontier

theorem fuse_parent_child {n : Nat} {p q t : Space} {c : Int}
    (hc : c≠0) (dim : p.key.free=q.key.free+1)
    (h : difference n p q=some t) :
    fuse n (p,c) (q,-c)=some (t,c) ∧ fuse n (q,-c) (p,c)=some (t,c) := by
  have ne : c≠ -c := by omega
  have ne' : -c≠c := Ne.symm ne
  have back : difference n q p=none := by
    unfold difference
    have e : q.key.free≠p.key.free+1 := by omega
    simp [e]
  constructor
  · simp [fuse,ne,h]
  · simp [fuse,ne',back,h]

theorem compress_parent_child {n : Nat} {p q t : Space} {c : Int}
    (hc : c≠0) (dim : p.key.free=q.key.free+1)
    (h : difference n p q=some t) :
    compress n [(p,c),(q,-c)]=[(t,c)] := by
  have ne : p.key≠q.key := by
    intro e
    have eq := congrArg Key.free e
    omega
  have pair := fuse_parent_child hc dim h
  have comp : compact [(p,c),(q,-c)]=[(q,-c),(p,c)] := by
    simp [compact,consolidate,insert,nonzero,Ne.symm ne,hc]
  unfold compress
  rw [comp]
  have once : fuseOnce n [(q,-c),(p,c)]=some [(t,c)] := by
    simp [fuseOnce,pullFuse,pair.2]
  change fuseLoop n 2 [(q,-c),(p,c)]=[(t,c)]
  rw [fuseLoop,once]
  have c1 : compact [(t,c)]=[(t,c)] := by simp [compact,consolidate,insert,nonzero,hc]
  change fuseLoop n 1 (compact [(t,c)])=[(t,c)]
  rw [c1]
  rfl

theorem signed_unit_branch_length {n : Nat} {s : Space} {r : Row} (c : Int)
    (hs : s.Valid n) (hr : r.1.length≤n) :
    (compress n (branch n [r] (s,c))).length≤1 := by
  cases hi : impliedRow s r
  · cases hf : refutedRow s r
    · obtain ⟨p,q,ep,eq,dim,half⟩ := nonconstant_cut hs hr hi hf
      have hp := intersect_valid hs (singleton_bounded hr) ep
      have sub : Included n p s := fun a len m => ((cut_model hs hr ep a len).mp m).1
      obtain ⟨t,diff⟩ := difference_complete hs hp sub dim
      have br : branch n [r] (s,c)=[(s,c),(p,-c)] := by simp [branch,ep]
      rw [br]
      by_cases h : c=0
      · subst c
        have e : compact [(s,0),(p,-0)]=[] := by
          by_cases eq : p.key=s.key <;> simp [compact,consolidate,insert,nonzero,eq]
        rw [compress,e]
        change (fuseLoop n 2 []).length≤1
        simp [fuseLoop,fuseOnce]
      · rw [compress_parent_child h dim diff]
        simp
    · have e : intersect n s [r]=none := by simp [intersect,hi,hf]
      have br : branch n [r] (s,c)=[(s,c)] := by simp [branch,e]
      rw [br]
      exact compress_length _ _
  · have e : intersect n s [r]=some s := by simp [intersect,hi]
    have br : branch n [r] (s,c)=[(s,c),(s,-c)] := by simp [branch,e]
    rw [br]
    have z : -c+c=0 := by omega
    simp [compress,compact,consolidate,insert,nonzero,fuseLoop,fuseOnce,z]

end PvsNP.CNF.Affine.Frontier

namespace PvsNP.CNF.Affine.Frontier

def signedStep (n : Nat) (c : List FormLiteral) (s : State) : State :=
  compress n (expand n (falseRows c) s)

theorem signed_step_valid {n : Nat} {c : List FormLiteral} {s : State}
    (hs : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) : Valid n (signedStep n c s) :=
  compress_valid (expand_valid hs (false_rows_bounded hc))

theorem signed_step_unit {n : Nat} {c : List FormLiteral} {s : State}
    (hs : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n)
    (unit : c.length≤1) (one : s.length≤1) :
    (signedStep n c s).length≤1 := by
  cases s with
  | nil => simp [signedStep,expand,compress,compact,consolidate,fuseLoop]
  | cons t ts =>
    have e : ts=[] := List.length_eq_zero_iff.mp (by change ts.length+1≤1 at one; omega)
    subst ts
    cases c with
    | nil =>
      have eq : intersect n t.1 []=some t.1 := rfl
      have br : expand n (falseRows []) [t]=[t,(t.1,-t.2)] := by simp [expand,falseRows,branch,eq]
      have z : -t.2+t.2=0 := by omega
      simp [signedStep,br,compress,compact,consolidate,insert,nonzero,fuseLoop,fuseOnce,z]
    | cons l ls =>
      have e : ls=[] := List.length_eq_zero_iff.mp (by change ls.length+1≤1 at unit; omega)
      subst ls
      obtain ⟨sp,c⟩ := t
      have hb : (falseRow l).1.length≤n := hc l (by simp)
      have ht := hs (sp,c) (by simp)
      change (compress n (branch n [falseRow l] (sp,c)++[])).length≤1
      rw [List.append_nil]
      exact signed_unit_branch_length c ht hb

def signedTrace (n : Nat) : FormCNF → State → List State
  | [],s => [s]
  | c::f,s => s::signedTrace n f (signedStep n c s)

theorem signed_unit_trace_one {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n f) (units : UnitForms f) (one : s.length≤1) :
    ∀ t∈signedTrace n f s,t.length≤1 := by
  induction f generalizing s with
  | nil =>
    intro t ht
    have e : t=s := by simpa [signedTrace] using ht
    subst t
    exact one
  | cons c f ih =>
    have hc := fun l hl => hf c (by simp) l hl
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact one
    · exact ih (signed_step_valid hs hc) ht (fun d hd => units d (by simp [hd]))
        (signed_step_unit hs hc (units c (by simp)) one) t hm

theorem signed_affine_units_one {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (units : UnitForms f) :
    ∀ t∈signedTrace n f (initial n rs),t.length≤1 :=
  signed_unit_trace_one (initial_valid hr) hf units (initial_length_le _ _)

end PvsNP.CNF.Affine.Frontier
