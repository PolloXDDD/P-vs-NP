import PvsNP.SignedCover

/-! A pruned clause-subset transform. Domains store the still permitted
values of each variable. Selecting a clause event restricts them.
Identical child domains cancel exactly; an empty domain makes the
entire subtree zero. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

abbrev Domain := Bool × Bool

def fullDomains (rs : List Row) : List Domain := List.replicate rs.length (true,true)

def domainWeight (ds : List Domain) : Int :=
  (ds.map fun d => indicator d.1+indicator d.2).prod

def blocked (ds : List Domain) : Bool :=
  ds.any (fun d => !d.1 && !d.2)

def cutRow (r : Row) : Row := (r.1.tail,r.2.tail)

def restrictDomain (r : Row) (d : Domain) : Domain :=
  (d.1 && !(r.1.headD false),d.2 && !(r.2.headD false))

def restrictDomains (rs : List Row) (ds : List Domain) : List Domain :=
  List.zipWith restrictDomain rs ds

def weightedEvent (rs : List Row) (ds : List Domain) (s : Bits) : Int :=
  (List.zipWith (fun r d =>
    indicator (d.1 && disjoint r.1 s)+indicator (d.2 && disjoint r.2 s)) rs ds).prod

theorem full_weighted (rs : List Row) (s : Bits) :
    weightedEvent rs (fullDomains rs) s=eventCount rs s := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [weightedEvent,fullDomains,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,
      Bool.true_and,List.prod_cons,eventCount,List.map_cons]
    change (indicator (disjoint r.1 s)+indicator (disjoint r.2 s))*
      weightedEvent rs (fullDomains rs) s=available r s*eventCount rs s
    rw [ih]
    rfl

theorem cut_rect {m : Nat} {rs : List Row} (rect : Rectangular (m+1) rs) :
    Rectangular m (rs.map cutRow) := by
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  have e := rect v hv
  simp only [cutRow,List.length_tail,e]
  omega

theorem restricted_length (rs : List Row) (ds : List Domain)
    (len : ds.length=rs.length) : (restrictDomains rs ds).length=rs.length := by
  simp [restrictDomains,len]

theorem weighted_nil {rs : List Row} {ds : List Domain} (rect : Rectangular 0 rs)
    (len : ds.length=rs.length) : weightedEvent rs ds []=domainWeight ds := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [weightedEvent,domainWeight]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have rr := rect r (by simp)
      have ht : Rectangular 0 rs := fun x hx => rect x (by simp [hx])
      have lt : ds.length=rs.length := by simpa using len
      have a : r.1=[] := List.length_eq_zero_iff.mp rr.1
      have b : r.2=[] := List.length_eq_zero_iff.mp rr.2
      change (indicator (d.1 && disjoint r.1 [])+indicator (d.2 && disjoint r.2 []))*
        weightedEvent rs ds []=(indicator d.1+indicator d.2)*domainWeight ds
      rw [a,b,ih ht lt]
      simp [disjoint]

theorem weighted_step {m : Nat} {rs : List Row} {ds : List Domain}
    (rect : Rectangular (m+1) rs) (len : ds.length=rs.length)
    (b : Bool) (s : Bits) :
    weightedEvent rs ds (b::s)=
      weightedEvent (rs.map cutRow) (if b then restrictDomains rs ds else ds) s := by
  induction rs generalizing ds with
  | nil => cases ds <;> cases b <;> simp_all [weightedEvent,restrictDomains]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have rr := rect r (by simp)
      have ht : Rectangular (m+1) rs := fun x hx => rect x (by simp [hx])
      have lt : ds.length=rs.length := by simpa using len
      obtain ⟨u,v⟩ := r
      cases u with
      | nil => simp at rr
      | cons x xs =>
        cases v with
        | nil => simp at rr
        | cons y ys =>
          cases b <;>
            simp only [weightedEvent,List.zipWith_cons_cons,List.prod_cons,List.map_cons,
              Bool.false_eq_true,ite_false,ite_true,restrictDomains,restrictDomain,
              List.headD_cons,cutRow,List.tail_cons,disjoint,Bool.and_false,
              Bool.and_true,Bool.not_false,Bool.true_and] at *
          · exact congrArg ((indicator (d.1 && disjoint xs s)+indicator (d.2 && disjoint ys s))*·)
              (ih ht lt)
          · simp only [Bool.and_assoc]
            exact congrArg ((indicator (d.1 && (!x && disjoint xs s))+
              indicator (d.2 && (!y && disjoint ys s)))*·) (ih ht lt)

theorem blocked_weighted {rs : List Row} {ds : List Domain}
    (len : ds.length=rs.length) (h : blocked ds=true) (s : Bits) :
    weightedEvent rs ds s=0 := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [blocked]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have lt : ds.length=rs.length := by simpa using len
      simp only [blocked,List.any_cons,Bool.or_eq_true] at h
      change (indicator (d.1 && disjoint r.1 s)+indicator (d.2 && disjoint r.2 s))*
        weightedEvent rs ds s=0
      rcases h with h | h
      · have e : d.1=false ∧ d.2=false := by
          simpa only [Bool.and_eq_true,Bool.not_eq_true'] using h
        simp [e,indicator]
      · rw [ih lt h,Int.mul_zero]

theorem signed_zero (m : Nat) : signed m (fun _ => 0)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [signed,ih]

/-- Exact recursive signed sum with two semantic pruning rules.
No bound on the number of remaining branches is assumed. -/
def fast : Nat → List Row → List Domain → Int
  | m,rs,ds =>
    if blocked ds then 0 else
    match m with
    | 0 => domainWeight ds
    | n+1 =>
      let next := restrictDomains rs ds
      if next=ds then 0
      else fast n (rs.map cutRow) ds-fast n (rs.map cutRow) next

theorem fast_exact {m : Nat} {rs : List Row} {ds : List Domain}
    (rect : Rectangular m rs) (len : ds.length=rs.length) :
    fast m rs ds=signed m (weightedEvent rs ds) := by
  induction m generalizing rs ds with
  | zero =>
    rw [fast]
    split
    next h => exact (blocked_weighted len h []).symm
    next h => exact (weighted_nil rect len).symm
  | succ n ih =>
    rw [fast]
    split
    next h =>
      rw [signed_congr (n+1) (fun s _ => blocked_weighted len h s),signed_zero]
    next h =>
      simp only [signed]
      rw [signed_congr n (fun s _ => weighted_step rect len false s),
          signed_congr n (fun s _ => weighted_step rect len true s)]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      split
      next e => rw [e,Int.sub_self]
      next e =>
        rw [ih (cut_rect rect) (by simpa using len),
          ih (cut_rect rect) (by simpa using restricted_length rs ds len)]

def fastCount (m : Nat) (rs : List Row) : Int := fast m rs (fullDomains rs)

theorem fastCount_exact {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    fastCount m rs=algebraicCount m rs := by
  rw [fastCount,fast_exact rect (by simp [fullDomains]),algebraicCount]
  exact signed_congr m (fun s _ => full_weighted rs s)

theorem fastCount_cnf (f : Formula) :
    0<fastCount f.length (compile f (canonicalOrder f)) ↔ Satisfiable f := by
  rw [fastCount_exact (compile_rectangular f _)]
  exact algebraic_cnf f

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

/-- Instrument the exact same recursion with the number of visited
nodes, including pruned leaves. These are not Turing-machine steps. -/
def fastStats : Nat → List Row → List Domain → Int × Nat
  | m,rs,ds =>
    if blocked ds then (0,1) else
    match m with
    | 0 => (domainWeight ds,1)
    | n+1 =>
      let next := restrictDomains rs ds
      if next=ds then (0,1)
      else
        let a := fastStats n (rs.map cutRow) ds
        let b := fastStats n (rs.map cutRow) next
        (a.1-b.1,1+a.2+b.2)

theorem stats_exact (m : Nat) (rs : List Row) (ds : List Domain) :
    (fastStats m rs ds).1=fast m rs ds := by
  induction m generalizing rs ds with
  | zero => simp only [fastStats,fast]; split <;> rfl
  | succ m ih =>
    simp only [fastStats,fast]
    split
    · rfl
    · split
      · rfl
      · simp only [ih]

theorem stats_bound (m : Nat) (rs : List Row) (ds : List Domain) :
    (fastStats m rs ds).2+1≤2^(m+1) := by
  induction m generalizing rs ds with
  | zero => simp only [fastStats]; split <;> simp
  | succ m ih =>
    simp only [fastStats]
    split
    · simp
      exact Nat.pow_le_pow_right (show 0<2 by decide) (by omega : 1≤m+1+1)
    · split
      · simp
        exact Nat.pow_le_pow_right (show 0<2 by decide) (by omega : 1≤m+1+1)
      · have a := ih (rs.map cutRow) ds
        have b := ih (rs.map cutRow) (restrictDomains rs ds)
        simp only [Nat.pow_succ] at *
        omega

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
