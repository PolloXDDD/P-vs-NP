import PvsNP.SignedFrontierBounds

/-! Eliminate a variable's domain as soon as no remaining clause can
observe it. Its allowed cardinality becomes an integer coefficient.
This is an exact quotient of the remaining signed computation. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def inactive (r : Row) : Bool :=
  r.1.all (!·) && r.2.all (!·)

def keepRows (rs : List Row) : List Row := rs.filter (fun r => !(inactive r))

def keepDomains : List Row → List Domain → List Domain
  | r::rs,d::ds => if inactive r then keepDomains rs ds else d::keepDomains rs ds
  | _,_ => []

def domainSize (d : Domain) : Int := indicator d.1+indicator d.2

def eliminatedWeight : List Row → List Domain → Int
  | r::rs,d::ds =>
    if inactive r then domainSize d*eliminatedWeight rs ds else eliminatedWeight rs ds
  | _,_ => 1

theorem all_false_replicate {bs : Bits} (h : bs.all (!·)=true) :
    bs=List.replicate bs.length false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at h
    rw [h.1,List.length_cons,List.replicate_succ,←ih h.2]

theorem inactive_events {m : Nat} {r : Row} (rect : r.1.length=m ∧ r.2.length=m)
    (h : inactive r=true) {s : Bits} (len : s.length=m) (d : Domain) :
    indicator (d.1 && disjoint r.1 s)+indicator (d.2 && disjoint r.2 s)=domainSize d := by
  simp only [inactive,Bool.and_eq_true] at h
  have a := all_false_replicate h.1
  have b := all_false_replicate h.2
  rw [rect.1,←len] at a
  rw [rect.2,←len] at b
  simp [a,b,disjoint_zero,domainSize]

theorem keep_rect {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    Rectangular m (keepRows rs) :=
  fun r hr => rect r (List.mem_filter.mp hr).1

theorem keep_length {rs : List Row} {ds : List Domain} (len : ds.length=rs.length) :
    (keepDomains rs ds).length=(keepRows rs).length := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [keepDomains,keepRows]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have e := ih (by simpa using len : ds.length=rs.length)
      cases h : inactive r <;> simp [keepDomains,keepRows,h] at * <;> exact e

theorem projection_event {m : Nat} {rs : List Row} {ds : List Domain}
    (rect : Rectangular m rs) (len : ds.length=rs.length)
    {s : Bits} (sl : s.length=m) :
    weightedEvent rs ds s=eliminatedWeight rs ds*weightedEvent (keepRows rs) (keepDomains rs ds) s := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [weightedEvent,eliminatedWeight,keepRows,keepDomains]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have rr := rect r (by simp)
      have rt : Rectangular m rs := fun a ha => rect a (by simp [ha])
      have lt : ds.length=rs.length := by simpa using len
      have tail := ih rt lt
      change (indicator (d.1 && disjoint r.1 s)+indicator (d.2 && disjoint r.2 s))*
        weightedEvent rs ds s=_
      cases h : inactive r
      · simp only [keepDomains,keepRows,List.filter_cons,h,Bool.not_false,ite_true,
          Bool.false_eq_true,ite_false,eliminatedWeight,weightedEvent,List.zipWith_cons_cons,
          List.prod_cons]
        change _ * weightedEvent rs ds s = eliminatedWeight rs ds * (_ * weightedEvent (keepRows rs) (keepDomains rs ds) s)
        rw [tail]
        ac_rfl
      · simp only [keepDomains,keepRows,List.filter_cons,h,Bool.not_true,Bool.false_eq_true,
          ite_false,ite_true,eliminatedWeight]
        change _ * weightedEvent rs ds s = (domainSize d * eliminatedWeight rs ds) * weightedEvent (keepRows rs) (keepDomains rs ds) s
        rw [inactive_events rr h sl d,tail,Int.mul_assoc]

theorem projection_fast {m : Nat} {rs : List Row} {ds : List Domain}
    (rect : Rectangular m rs) (len : ds.length=rs.length) :
    fast m rs ds=eliminatedWeight rs ds*fast m (keepRows rs) (keepDomains rs ds) := by
  rw [fast_exact rect len,fast_exact (keep_rect rect) (keep_length len),←signed_mul]
  exact signed_congr m (fun s sl => projection_event rect len sl)

def projectEntry (rs : List Row) (e : Entry) : Entry :=
  (keepDomains rs e.1,e.2*eliminatedWeight rs e.1)

def project (rs : List Row) (fs : Frontier) : Frontier :=
  compact (fs.map (projectEntry rs))

theorem project_aligned {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    Aligned (keepRows rs) (project rs fs) := by
  apply compact_aligned
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact keep_length (h a ha)

theorem project_eval {m : Nat} {rs : List Row} {fs : Frontier}
    (rect : Rectangular m rs) (h : Aligned rs fs) :
    linear (fast m (keepRows rs)) (project rs fs)=linear (fast m rs) fs := by
  rw [project,compact_fast]
  induction fs with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,linear,projectEntry,ht]
    rw [projection_fast rect (h e (by simp)),Int.mul_assoc]

theorem project_cardinality {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    (project rs fs).length≤3^(keepRows rs).length :=
  live_key_bound (project_aligned h) (compact_unique _) (fun _ he => (compact_live he).2)

def projectedRun : Nat → List Row → Frontier → Int
  | 0,_,fs => linear domainWeight fs
  | m+1,rs,fs =>
    let tail := rs.map cutRow
    let next := advance rs fs
    projectedRun m (keepRows tail) (project tail next)

theorem projected_exact {m : Nat} {rs : List Row} {fs : Frontier}
    (rect : Rectangular m rs) (h : Aligned rs fs) :
    projectedRun m rs fs=linear (fast m rs) fs := by
  induction m generalizing rs fs with
  | zero => simp [projectedRun,show fast 0 rs=domainWeight from funext (fast_zero_weight rs)]
  | succ m ih =>
    simp only [projectedRun]
    rw [ih (keep_rect (cut_rect rect)) (project_aligned (advance_aligned h)),
      project_eval (cut_rect rect) (advance_aligned h),advance_eval rect h]

def projectedCount (m : Nat) (rs : List Row) : Int :=
  projectedRun m (keepRows rs) (project rs [(fullDomains rs,1)])

theorem projected_count_exact {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    projectedCount m rs=fastCount m rs := by
  have h : Aligned rs [(fullDomains rs,1)] := by simp [Aligned,fullDomains]
  rw [projectedCount,projected_exact (keep_rect rect) (project_aligned h),project_eval rect h]
  simp [linear,fastCount]

theorem projected_cnf (f : Formula) :
    0<projectedCount f.length (compile f (canonicalOrder f)) ↔ Satisfiable f := by
  rw [projected_count_exact (compile_rectangular f _)]
  exact fastCount_cnf f

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
