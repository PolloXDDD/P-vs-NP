import PvsNP.AffineFusionDecision

/-! Completeness of the sibling-union guard for distinct
parallel cosets. The dimension argument uses exact finite cardinality
without enumerating assignments in the algorithm. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_add total_congr)

theorem cut_cardinality {n : Nat} {p s t : Space} {r : Row}
    (hp : p.Valid n) (hr : r.1.length≤n)
    (es : intersect n p [r]=some s) (et : intersect n p [complementRow r]=some t) :
    (2:Nat)^p.key.free=2^s.key.free+2^t.key.free := by
  have hs := intersect_valid hp (singleton_bounded hr) es
  have ht := intersect_valid hp (complement_bounded hr) et
  have eq : total n (fun a => indicator (systemTest p.basis a))=
      total n (fun a => indicator (systemTest s.basis a)+indicator (systemTest t.basis a)) := by
    apply total_congr
    intro a len
    have e := cut_partition hp hr len
    rwa [es,et] at e
  rw [total_add,total_filter_length,total_filter_length,total_filter_length,
    ←models,←models,←models,models_length hp,models_length hs,models_length ht] at eq
  apply Int.ofNat.inj
  change (↑((2:Nat)^p.key.free) : Int)=↑((2:Nat)^s.key.free+2^t.key.free)
  rw [Int.natCast_add]
  exact eq

theorem powers_partition {p s t : Nat} (e : (2:Nat)^p=2^s+2^t) :
    p=s+1 ∧ s=t := by
  have ps : 0<(2:Nat)^s := Nat.pow_pos (by decide)
  have pt : 0<(2:Nat)^t := Nat.pow_pos (by decide)
  have ls : s<p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have lt : t<p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have same : s=t := by
    by_cases h : s<t
    · have h1 := Nat.pow_lt_pow_right (by decide : 1<2) h
      have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤p by omega)
      rw [Nat.pow_succ] at h2
      omega
    · by_cases h' : t<s
      · have h1 := Nat.pow_lt_pow_right (by decide : 1<2) h'
        have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤p by omega)
        rw [Nat.pow_succ] at h2
        omega
      · omega
  subst t
  have eq : (2:Nat)^p=2^(s+1) := by rw [Nat.pow_succ]; omega
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq)
  have ge := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq.symm)
  exact ⟨by omega,rfl⟩

theorem cut_dimensions {n : Nat} {p s t : Space} {r : Row}
    (hp : p.Valid n) (hr : r.1.length≤n)
    (es : intersect n p [r]=some s) (et : intersect n p [complementRow r]=some t) :
    p.key.free=s.key.free+1 ∧ s.key.free=t.key.free :=
  powers_partition (cut_cardinality hp hr es et)

theorem add_row_truth (r s : Row) (a : Bits) :
    rowTest (addRow r s) a=(rowTest r a==rowTest s a) := by
  unfold rowTest addRow
  change (dot (addBits r.1 s.1) a==Bool.xor r.2 s.2)=_
  rw [dot_add]
  cases dot r.1 a <;> cases dot s.1 a <;> cases r.2 <;> cases s.2 <;> decide

theorem add_row_both {r s : Row} {a : Bits}
    (h : Holds r a) (h' : Holds s a) : Holds (addRow r s) a :=
  (add_row_holds h).mpr h'

theorem add_row_neither {r s : Row} {a : Bits}
    (h : ¬Holds r a) (h' : ¬Holds s a) : Holds (addRow r s) a := by
  have a1 : rowTest r a=false := Bool.eq_false_iff.mpr (fun e => h (by simpa [rowTest,Holds] using e))
  have a2 : rowTest s a=false := Bool.eq_false_iff.mpr (fun e => h' (by simpa [rowTest,Holds] using e))
  have ev : rowTest (addRow r s) a=true := by rw [add_row_truth,a1,a2]; rfl
  simpa [rowTest,Holds] using ev

/-- All equations of s are constant on t. Together with equal
dimensions, this is the parallel-coset hypothesis. -/
def Parallel (s t : Space) : Prop :=
  ∀ r∈s.basis,impliedRow t r=true ∨ refutedRow t r=true

theorem weaken_left {s t : Space} {r : Row} {a : Bits}
    (hm : r∈s.basis) (m : Model s.basis a) :
    Model (weaken t r s.basis) a := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  split
  · exact add_row_both (m x hx) (m r hm)
  · exact m x hx

theorem weaken_right {n : Nat} {s t : Space} {r : Row} {a : Bits}
    (ht : t.Valid n) (h : Parallel s t)
    (ref : refutedRow t r=true) (len : a.length=n) (m : Model t.basis a) :
    Model (weaken t r s.basis) a := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  split
  next yes =>
    exact add_row_neither (refuted_row_sound ht len m yes) (refuted_row_sound ht len m ref)
  next no =>
    exact implied_row_sound ht len m ((h x hx).resolve_right no)

theorem weaken_recover {s t : Space} {r : Row} {a : Bits}
    (m : Model (weaken t r s.basis) a) (h : Holds r a) :
    Model s.basis a := by
  intro x hx
  have eq := m _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  split at eq
  · have e : rowTest (addRow x r) a=true := by simpa [rowTest,Holds] using eq
    have rh : rowTest r a=true := by simpa [rowTest,Holds] using h
    rw [add_row_truth,rh] at e
    have ev : rowTest x a=true := by simpa using e
    simpa [rowTest,Holds] using ev
  · exact eq

theorem join_complete {n : Nat} {s t : Space}
    (hs : s.Valid n) (ht : t.Valid n)
    (dim : s.key.free=t.key.free) (distinct : s.key≠t.key)
    (parallel : Parallel s t) : ∃ p,join n s t=some p := by
  unfold join
  have guard : (s.key.free==t.key.free && s.key != t.key)=true := by simp [dim,distinct]
  simp only [guard,ite_true]
  cases er : s.basis.find? (refutedRow t) with
  | none =>
    have sub : Included n t s := by
      intro a len m r hr
      exact implied_row_sound ht len m ((parallel r hr).resolve_right (List.find?_eq_none.mp er r hr))
    exact False.elim (distinct (dimension_equal_key ht hs sub dim.symm).symm)
  | some r =>
    have mem := List.mem_of_find?_eq_some er
    have ref := List.find?_some er
    have rb := hs.1 r mem
    have wb := weaken_bounded rb hs.1 (q:=t)
    obtain ⟨a,al,ma⟩ := valid_has_model hs
    have mw := weaken_left (t:=t) mem ma
    cases ep : normalizeSpace n (weaken t r s.basis) with
    | none => exact False.elim (normalize_space_none wb ep a al mw)
    | some p =>
      have hp := (normalize_space_valid wb ep).1
      have pe := (normalize_space_valid wb ep).2.1
      have pa := (pe a al).mpr mw
      obtain ⟨b,bl,mb⟩ := valid_has_model ht
      have pb := (pe b bl).mpr (weaken_right ht parallel ref bl mb)
      obtain ⟨u,eu,mu⟩ := intersect_model_exact hp (singleton_bounded rb) al pa
        (singleton_model (ma r mem))
      obtain ⟨v,ev,mv⟩ := intersect_model_exact hp (complement_bounded rb) bl pb
        (singleton_model ((complement_holds r b).mpr (refuted_row_sound ht bl mb ref)))
      have hu := intersect_valid hp (singleton_bounded rb) eu
      have hv := intersect_valid hp (complement_bounded rb) ev
      have eq : Equiv n u.basis s.basis := by
        intro w wl
        constructor
        · intro m
          obtain ⟨pm,rm⟩ := (cut_model hp rb eu w wl).mp m
          exact weaken_recover ((pe w wl).mp pm) rm
        · intro m
          exact (cut_model hp rb eu w wl).mpr ⟨(pe w wl).mpr (weaken_left (t:=t) mem m),m r mem⟩
      have ke := (canonical_iff hu.1 hs.1).mpr eq
      rw [hu.2,hs.2] at ke
      have ku := Option.some.inj ke
      have d := cut_dimensions hp rb eu ev
      have sub : Included n t v := by
        intro w wl m
        exact (cut_model hp (show (complementRow r).1.length≤n from rb) ev w wl).mpr
          ⟨(pe w wl).mpr (weaken_right ht parallel ref wl m),
            (complement_holds r w).mpr (refuted_row_sound ht wl m ref)⟩
      have dv : t.key.free=v.key.free := dim.symm.trans ((congrArg Key.free ku).symm.trans d.2)
      have kv := dimension_equal_key ht hv sub dv
      exact ⟨p,by simp [ep,eu,ev,matchesSpace,ku,kv.symm]⟩

end PvsNP.CNF.Affine
