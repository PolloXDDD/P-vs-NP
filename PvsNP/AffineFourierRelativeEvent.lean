import PvsNP.AffineFourierSemanticBounds

/-! The rank of a forbidden event relative to its feasible base
is exact after reparametrization. Base equations contribute
zero rank in the free coordinates, even if they appear in every
original event basis. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator total total_congr indicator_and)

def pullRow (p : Space) (r : Row) : Row :=
  let t := rowForm p r
  (t.1,Bool.xor t.2 r.2)

def pullRows (p : Space) (rs : System) : System := rs.map (pullRow p)

theorem pull_row_exact (p : Space) (r : Row) (w : Bits) :
    rowTest (pullRow p r) w=rowTest r (p.key.run w) := by
  have e := row_form_eval p r w
  change (dot (rowForm p r).1 w==Bool.xor (rowForm p r).2 r.2)=(dot r.1 (p.key.run w)==r.2)
  rw [←e]
  unfold evalForm
  cases (rowForm p r).2 <;> cases r.2 <;> cases dot (rowForm p r).1 w <;> rfl

theorem pull_rows_exact (p : Space) (rs : System) (w : Bits) :
    systemTest (pullRows p rs) w=systemTest rs (p.key.run w) := by
  simp [pullRows,systemTest,List.all_map,Function.comp_def,pull_row_exact]

theorem pull_rows_bounded {n : Nat} {p : Space} (hp : p.Valid n) (rs : System) :
    Bounded p.key.free (pullRows p rs) := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  exact row_form_bound hp u

def relativeSpace (p s : Space) : Option Space :=
  normalizeSpace p.key.free (pullRows p s.basis)

theorem relative_space_test {n : Nat} {p s : Space} (hp : p.Valid n)
    {w : Bits} (wl : w.length=p.key.free) :
    Space.test (relativeSpace p s) w=systemTest s.basis (p.key.run w) := by
  rw [←pull_rows_exact]
  cases e : relativeSpace p s with
  | none =>
    change false=systemTest (pullRows p s.basis) w
    exact (Bool.eq_false_iff.mpr (fun h =>
      normalize_space_none (pull_rows_bounded hp _) e w wl ((system_test_exact _ _).mp h))).symm
  | some t =>
    change systemTest t.basis w=systemTest (pullRows p s.basis) w
    exact Bool.eq_iff_iff.mpr (by
      simp only [system_test_exact]
      exact (normalize_space_valid (pull_rows_bounded hp _) e).2.1 w wl)

theorem relative_space_dimension {n : Nat} {p s : Space}
    (hp : p.Valid n) (hs : s.Valid n) (sub : Included n s p) :
    ∃ t,relativeSpace p s=some t ∧ t.Valid p.key.free ∧
      t.key.free=s.key.free ∧ t.basis.length+s.key.free=p.key.free := by
  obtain ⟨a,len,m⟩ := valid_has_model hs
  obtain ⟨w,wl,run⟩ := space_covers hp len (sub a len m)
  have yes := relative_space_test (s:=s) hp wl
  rw [run,(system_test_exact _ _).mpr m] at yes
  cases e : relativeSpace p s with
  | none => rw [e] at yes; contradiction
  | some t =>
    obtain ⟨hv,eq,dim⟩ := normalize_space_valid (pull_rows_bounded hp _) e
    have h := kernel_seed_sum hp (fun a => indicator (systemTest s.basis a))
    have left : total n (fun a => indicator (systemTest p.basis a)*indicator (systemTest s.basis a))=
        total n (fun a => indicator (systemTest s.basis a)) := by
      apply total_congr
      intro b bl
      cases eb : systemTest s.basis b
      · simp [indicator]
      · have h := (system_test_exact _ _).mpr (sub b bl ((system_test_exact _ _).mp eb))
        simp [indicator,h]
    have right : total p.key.free (fun w => indicator (systemTest s.basis (p.key.run w)))=
        total p.key.free (fun w => indicator (systemTest t.basis w)) := by
      apply total_congr
      intro v vl
      have q := relative_space_test (s:=s) hp vl
      rw [e] at q
      exact congrArg indicator q.symm
    rw [left,right,total_space hs,total_space hv] at h
    have en : (2:Nat)^s.key.free=2^t.key.free := by exact_mod_cast h
    have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq en)
    have ge := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq en.symm)
    have same : t.key.free=s.key.free := by omega
    exact ⟨t,rfl,hv,same,by omega⟩

def relativeEvents (p : Union.Problem) : Union.Events :=
  p.2.filterMap (relativeSpace p.1)

theorem relative_events_valid {n : Nat} {p : Union.Problem} (hp : p.Valid n) :
    Union.Valid p.1.key.free (relativeEvents p) := by
  intro t ht
  obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp ht
  exact (normalize_space_valid (pull_rows_bounded hp.1 _) e).1

theorem relative_events_exact {n : Nat} {p : Union.Problem} (hp : p.Valid n)
    {w : Bits} (wl : w.length=p.1.key.free) :
    Union.hit (relativeEvents p) w=Union.hit p.2 (p.1.key.run w) := by
  unfold relativeEvents
  generalize p.2=es
  induction es with
  | nil => rfl
  | cons s es ih =>
    rw [List.filterMap_cons]
    have h := relative_space_test (s:=s) hp.1 wl
    cases e : relativeSpace p.1 s with
    | none =>
      rw [e] at h
      change false=systemTest s.basis (p.1.key.run w) at h
      change Union.hit (List.filterMap (relativeSpace p.1) es) w=
        (systemTest s.basis (p.1.key.run w) || Union.hit es (p.1.key.run w))
      rw [←h,ih]
      rfl
    | some t =>
      rw [e] at h
      change systemTest t.basis w=systemTest s.basis (p.1.key.run w) at h
      change (systemTest t.basis w || Union.hit (List.filterMap (relativeSpace p.1) es) w)=
        (systemTest s.basis (p.1.key.run w) || Union.hit es (p.1.key.run w))
      rw [h,ih]

def relativeFormula (p : Union.Problem) : FormCNF := Union.clauses (relativeEvents p)

theorem relative_formula_exact {n : Nat} {p : Union.Problem} (hp : p.Valid n)
    {w : Bits} (wl : w.length=p.1.key.free) :
    testForms (relativeFormula p) w=Union.allowed p (p.1.key.run w) := by
  rw [relativeFormula,Union.clauses_exact,relative_events_exact hp wl]
  have e := (system_test_exact _ _).mpr (key_run_model hp.1 w wl).2
  simp [Union.allowed,e]

theorem relative_formula_bound {n : Nat} {p : Union.Problem} (hp : p.Valid n)
    (hc : Union.Contained n p) {c : List FormLiteral} (hm : c∈relativeFormula p) :
    ∃ s∈p.2,c.length+s.key.free=p.1.key.free := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp ht
  obtain ⟨u,eu,_,_,rank⟩ := relative_space_dimension hp.1 (hp.2 s hs) (hc s hs)
  rw [e] at eu
  cases eu
  exact ⟨s,hs,by simpa [Union.eventClause] using rank⟩

theorem relative_reduced_no_units {n : Nat} {p : Union.Problem} (hp : p.Valid n)
    (hc : Union.Contained n p) (hr : Union.Reduced n p)
    {c : List FormLiteral} (hm : c∈relativeFormula p) : 2≤c.length := by
  obtain ⟨s,hs,e⟩ := relative_formula_bound hp hc hm
  have dim := Union.reduced_codim hp hc hr hs
  omega

end PvsNP.CNF.Affine.Fourier
