import PvsNP.SignedBoundary

/-! Absolute coefficient size remains linear in the number of input
rows and processed clauses, also when projection absorbs powers of two. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

theorem domainSize_bound (d : Domain) : (domainSize d).natAbs≤2 := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> decide

theorem eliminated_budget {rs : List Row} {ds : List Domain}
    (len : ds.length=rs.length) :
    (eliminatedWeight rs ds).natAbs*2^(keepRows rs).length≤2^rs.length := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [eliminatedWeight,keepRows]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have t := ih (by simpa using len)
      cases h : inactive r
      · simp only [eliminatedWeight,keepRows,List.filter_cons,h,Bool.not_false,ite_true,
          Bool.false_eq_true,ite_false,List.length_cons,Nat.pow_succ]
        change _ * (2^(keepRows rs).length*2)≤_
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right 2 t
      · simp only [eliminatedWeight,keepRows,List.filter_cons,h,Bool.not_true,
          Bool.false_eq_true,ite_false,ite_true,Int.natAbs_mul,List.length_cons,Nat.pow_succ]
        change (domainSize d).natAbs*(eliminatedWeight rs ds).natAbs*2^(keepRows rs).length≤_
        rw [Nat.mul_assoc,Nat.mul_comm (2^rs.length) 2]
        exact Nat.mul_le_mul (domainSize_bound d) t

theorem map_project_budget {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    mass (fs.map (projectEntry rs))*2^(keepRows rs).length≤mass fs*2^rs.length := by
  induction fs with
  | nil => simp [mass]
  | cons e es ih =>
    have b := eliminated_budget (h e (by simp))
    have tail := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,mass,projectEntry,Int.natAbs_mul,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left e.2.natAbs b) tail

theorem project_budget {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    mass (project rs fs)*2^(keepRows rs).length≤mass fs*2^rs.length :=
  Nat.le_trans (Nat.mul_le_mul_right _ (compact_mass _)) (map_project_budget h)

theorem state_budget (rs : List Row) (k : Nat) :
    mass (atStage rs k).2.2*2^(atStage rs k).1.length≤2^(rs.length+k) := by
  induction k with
  | zero =>
    have al : Aligned rs [(fullDomains rs,1)] := by simp [Aligned,fullDomains]
    simpa [atStage,initial,mass] using project_budget al
  | succ k ih =>
    let s := atStage rs k
    have v : Valid s := stage_valid rs k
    have al := advance_aligned v.1
    have p := project_budget al
    change mass (progress s).2.2*2^(progress s).1.length≤_
    calc
      _ ≤ mass (advance s.1 s.2.2)*2^(s.1.map cutRow).length := p
      _ ≤ (2*mass s.2.2)*2^s.1.length := by
        rw [List.length_map]
        exact Nat.mul_le_mul_right _ (advance_mass _ _)
      _ = 2*(mass s.2.2*2^s.1.length) := Nat.mul_assoc ..
      _ ≤ 2*2^(rs.length+k) := Nat.mul_le_mul_left 2 ih
      _ = 2^(rs.length+(k+1)) := by
        rw [←Nat.add_assoc, Nat.pow_succ]; exact Nat.mul_comm ..

theorem projected_coefficient_bound (rs : List Row) (k : Nat) {e : Entry}
    (h : e∈(atStage rs k).2.2) : e.2.natAbs≤2^(rs.length+k) := by
  have le := coefficient_le_mass h
  have p := state_budget rs k
  have z : 1≤2^(atStage rs k).1.length := Nat.one_le_pow _ _ (by decide)
  have b := Nat.mul_le_mul le z
  simpa using Nat.le_trans b p

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
