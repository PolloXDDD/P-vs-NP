import PvsNP.AffineUnitFusion

/-! For a consistent conjunction, the first-failure decomposition
emits exactly the rank increase, not one space per supplied equation.
Redundant equations do not contribute a coset. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

theorem intersection_model {n : Nat} {s t : Space} {rs : System}
    (hs : s.Valid n) (hr : Bounded n rs) (e : intersect n s rs=some t) :
    ∀ a : Bits,a.length=n → (Model t.basis a ↔ Model s.basis a ∧ Model rs a) := by
  intro a len
  have eq := intersect_exact hs hr len
  rw [e] at eq
  change systemTest t.basis a=(systemTest s.basis a && systemTest rs a) at eq
  rw [←system_test_exact t.basis a,eq,Bool.and_eq_true,system_test_exact,system_test_exact]

theorem model_cons_equations (r : Row) (rs : System) (a : Bits) :
    Model (r::rs) a ↔ Holds r a ∧ Model rs a :=
  model_cons r rs a

theorem reject_rows_codim {n : Nat} {s t : Space} {rs : System}
    (hs : s.Valid n) (hr : Bounded n rs) (e : intersect n s rs=some t) :
    (rejectRows n s rs).length+t.key.free=s.key.free := by
  induction rs generalizing s t with
  | nil =>
    have same : s=t := Option.some.inj e
    subst t
    simp [rejectRows]
  | cons r rs ih =>
    have rb := hr r (by simp)
    have rt : Bounded n rs := fun u hu => hr u (by simp [hu])
    have ht := intersect_valid hs hr e
    have ex := intersection_model hs hr e
    obtain ⟨a,len,mt⟩ := valid_has_model ht
    obtain ⟨ms,mc⟩ := (ex a len).mp mt
    obtain ⟨mr,mtail⟩ := (model_cons_equations r rs a).mp mc
    unfold rejectRows
    split
    next yes =>
      obtain ⟨u,eu,mu⟩ := intersect_model_exact hs rt len ms mtail
      have hu := intersect_valid hs rt eu
      have eq : Equiv n u.basis t.basis := by
        intro w wl
        constructor
        · intro m
          obtain ⟨sm,tm⟩ := (intersection_model hs rt eu w wl).mp m
          exact (ex w wl).mpr ⟨sm,(model_cons_equations r rs w).mpr
            ⟨implied_row_sound hs wl sm yes,tm⟩⟩
        · intro m
          obtain ⟨sm,tm⟩ := (ex w wl).mp m
          exact (intersection_model hs rt eu w wl).mpr ⟨sm,((model_cons_equations r rs w).mp tm).2⟩
      have k := (canonical_iff hu.1 ht.1).mpr eq
      rw [hu.2,ht.2] at k
      have dim := congrArg Key.free (Option.some.inj k)
      simpa [dim] using ih hs rt eu
    next no =>
      split
      next bad =>
        exact False.elim (refuted_row_sound hs len ms bad mr)
      next nr =>
        have hi := Bool.eq_false_iff.mpr no
        have hf := Bool.eq_false_iff.mpr nr
        obtain ⟨p,q,ep,eq,dim,half⟩ := nonconstant_cut hs rb hi hf
        have hp := intersect_valid hs (singleton_bounded rb) ep
        have pm := (cut_model hs rb ep a len).mpr ⟨ms,mr⟩
        obtain ⟨u,eu,um⟩ := intersect_model_exact hp rt len pm mtail
        have hu := intersect_valid hp rt eu
        have same : Equiv n u.basis t.basis := by
          intro w wl
          constructor
          · intro m
            obtain ⟨mp,mrest⟩ := (intersection_model hp rt eu w wl).mp m
            obtain ⟨sm,rm⟩ := (cut_model hs rb ep w wl).mp mp
            exact (ex w wl).mpr ⟨sm,(model_cons_equations r rs w).mpr ⟨rm,mrest⟩⟩
          · intro m
            obtain ⟨sm,rm⟩ := (ex w wl).mp m
            obtain ⟨mr',mt'⟩ := (model_cons_equations r rs w).mp rm
            exact (intersection_model hp rt eu w wl).mpr ⟨(cut_model hs rb ep w wl).mpr ⟨sm,mr'⟩,mt'⟩
        have k := (canonical_iff hu.1 ht.1).mpr same
        rw [hu.2,ht.2] at k
        have du := congrArg Key.free (Option.some.inj k)
        have h := ih hp rt eu
        simp only [ep,eq,Option.toList,Option.map_some,Option.getD_some,List.length_append,List.length_cons,List.length_nil]
        omega

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine.Frontier
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and total total_congr)

/-- Rank-aware emission: a consistent false-event intersection of
codimension zero removes the original space, codimension one or two
uses the exact disjoint complement, and larger codimension keeps
the two signed terms. This never depends on the raw equation count. -/
def rankBranch (n : Nat) (rs : System) (t : Entry) : State :=
  match intersect n t.1 rs with
  | none => [t]
  | some q =>
    if t.1.key.free=q.key.free then []
    else if t.1.key.free≤q.key.free+2 then directBranch n rs t
    else [t,(q,-t.2)]

theorem rank_branch_valid {n : Nat} {rs : System} {t : Entry}
    (ht : t.1.Valid n) (hr : Bounded n rs) : Valid n (rankBranch n rs t) := by
  unfold rankBranch
  cases e : intersect n t.1 rs
  · intro u hu
    have eq : u=t := by simpa using hu
    subst u
    exact ht
  · next q =>
    dsimp only
    split
    · intro u hu; contradiction
    · split
      · exact direct_valid ht hr
      · have ev := branch_valid ht hr
        rwa [branch,e] at ev

theorem rank_branch_value {n : Nat} {rs : System} {t : Entry} {a : Bits}
    (ht : t.1.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    value (rankBranch n rs t) a=entryValue t a*indicator (!systemTest rs a) := by
  unfold rankBranch
  cases e : intersect n t.1 rs
  · have ev := branch_value ht hr len
    rwa [branch,e] at ev
  · next q =>
    dsimp only
    have hq := intersect_valid ht hr e
    split
    next dim =>
      have sub : Included n q t.1 := fun w wl m => ((intersection_model ht hr e w wl).mp m).1
      have key := dimension_equal_key hq ht sub dim.symm
      have same := same_test hq ht key len
      have ev := branch_value ht hr len
      rw [branch,e] at ev
      dsimp only at ev
      simp only [value,Int.add_zero] at ev
      simp only [entryValue] at ev
      change t.2*indicator (systemTest t.1.basis a)+(-t.2)*indicator (systemTest q.basis a)=_ at ev
      rw [same,Int.neg_mul] at ev
      change 0=t.2*indicator (systemTest t.1.basis a)*indicator (!systemTest rs a)
      omega
    next _ =>
      split
      · exact direct_value ht hr len
      · have ev := branch_value ht hr len
        rwa [branch,e] at ev

theorem rank_branch_length {n : Nat} {rs : System} {t : Entry}
    (ht : t.1.Valid n) (hr : Bounded n rs) : (rankBranch n rs t).length≤2 := by
  unfold rankBranch
  cases e : intersect n t.1 rs
  · simp
  · next q =>
    dsimp only
    split
    · simp
    · split
      next le =>
        have d := reject_rows_codim ht hr e
        simp only [directBranch,List.length_map]
        omega
      next => simp

theorem rank_branch_mass {n : Nat} {rs : System} {t : Entry}
    (ht : t.1.Valid n) (hr : Bounded n rs) : mass (rankBranch n rs t)≤2*t.2.natAbs := by
  unfold rankBranch
  cases e : intersect n t.1 rs with
  | none => simp [mass]; omega
  | some q =>
    dsimp only
    split
    · simp [mass]
    · split
      next le =>
        have d := reject_rows_codim ht hr e
        have size : (rejectRows n t.1 rs).length≤2 := by omega
        rw [directBranch,mass_map_const]
        exact Nat.mul_le_mul_right _ size
      · simp [mass,Int.natAbs_neg]; omega

def rankStep (n : Nat) (c : List FormLiteral) (s : State) : State :=
  compress n (s.flatMap (rankBranch n (falseRows c)))

theorem rank_step_valid {n : Nat} {c : List FormLiteral} {s : State}
    (hs : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) : Valid n (rankStep n c s) := by
  apply compress_valid
  intro u hu
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hu
  exact rank_branch_valid (hs t ht) (false_rows_bounded hc) u hm

theorem rank_expand_value {n : Nat} {rs : System} {s : State} {a : Bits}
    (hs : Valid n s) (hr : Bounded n rs) (len : a.length=n) :
    value (s.flatMap (rankBranch n rs)) a=value s a*indicator (!systemTest rs a) := by
  induction s with
  | nil => simp [value]
  | cons t ts ih =>
    rw [List.flatMap_cons,value_append,rank_branch_value (hs t (by simp)) hr len,
      ih (fun u hu => hs u (by simp [hu])),value,Int.add_mul]

theorem rank_step_value {n : Nat} {c : List FormLiteral} {s : State} {a : Bits}
    (hs : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) (len : a.length=n) :
    value (rankStep n c s) a=value s a*indicator (formClauseTest c a) := by
  unfold rankStep
  have hr := false_rows_bounded hc
  have v : Valid n (s.flatMap (rankBranch n (falseRows c))) := by
    intro u hu
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hu
    exact rank_branch_valid (hs t ht) hr u hm
  rw [compress_value v len,rank_expand_value hs hr len,false_rows_exact]
  simp

def rankIterate (n : Nat) : FormCNF → State → State
  | [],s => s
  | c::f,s => rankIterate n f (rankStep n c s)

theorem rank_iterate_valid {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n f) : Valid n (rankIterate n f s) := by
  induction f generalizing s with
  | nil => exact hs
  | cons c f ih =>
    exact ih (rank_step_valid hs (fun l hl => hf c (by simp) l hl))
      (fun d hd l hl => hf d (by simp [hd]) l hl)

theorem rank_iterate_value {n : Nat} {f : FormCNF} {s : State} {a : Bits}
    (hs : Valid n s) (hf : FormBounded n f) (len : a.length=n) :
    value (rankIterate n f s) a=value s a*indicator (testForms f a) := by
  induction f generalizing s with
  | nil => simp [rankIterate,testForms,indicator]
  | cons c f ih =>
    have hc : ∀ l∈c,l.1.1.length≤n := fun l hl => hf c (by simp) l hl
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    rw [rankIterate,ih (rank_step_valid hs hc) ht,rank_step_value hs hc len,Int.mul_assoc,←indicator_and]
    rfl

def rankCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  scalar (rankIterate n f (initial n rs))

theorem rank_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    rankCount n rs f=Int.ofNat (countForms n rs f) := by
  unfold rankCount
  rw [scalar_exact (rank_iterate_valid (initial_valid hr) hf),count_forms_exact hr hf]
  have e : total n (value (rankIterate n f (initial n rs)))=
      total n (fun a => indicator (systemTest rs a && testForms f a)) := by
    apply total_congr
    intro a len
    rw [rank_iterate_value (initial_valid hr) hf len,initial_value hr len,indicator_and]
  rw [e,total_filter_length]
  rfl

end PvsNP.CNF.Affine.Frontier
