import PvsNP.SignedDomains

/-! A linear frontier of domain states. Merge equal keys by integer
addition, remove zero coefficients and impossible domains. The
invariant is equality against every remaining scalar evaluation,
not merely equality on one sample. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

abbrev Entry := List Domain × Int
abbrev Frontier := List Entry

def linear (f : List Domain → Int) : Frontier → Int
  | [] => 0
  | e::es => e.2*f e.1+linear f es

theorem linear_append (f : List Domain → Int) (xs ys : Frontier) :
    linear f (xs++ys)=linear f xs+linear f ys := by
  induction xs with
  | nil => simp [linear]
  | cons x xs ih => simp only [List.cons_append,linear,ih]; omega

def addEntry (e : Entry) : Frontier → Frontier
  | [] => [e]
  | a::as =>
    if a.1=e.1 then (a.1,a.2+e.2)::as else a::addEntry e as

def consolidate : Frontier → Frontier
  | [] => []
  | e::es => addEntry e (consolidate es)

def liveEntry (e : Entry) : Bool := e.2 != 0 && !(blocked e.1)

def compact (fs : Frontier) : Frontier :=
  (consolidate fs).filter liveEntry

theorem add_linear (f : List Domain → Int) (e : Entry) (fs : Frontier) :
    linear f (addEntry e fs)=e.2*f e.1+linear f fs := by
  induction fs with
  | nil => simp [addEntry,linear]
  | cons a as ih =>
    unfold addEntry
    split
    next h => simp only [linear,Int.add_mul,h]; omega
    next h => simp only [linear,ih]; omega

theorem consolidate_linear (f : List Domain → Int) (fs : Frontier) :
    linear f (consolidate fs)=linear f fs := by
  induction fs with
  | nil => rfl
  | cons e es ih => rw [consolidate,add_linear,linear,ih]

theorem linear_filter (f : List Domain → Int) (fs : Frontier) (p : Entry → Bool)
    (vanish : ∀ e∈fs, p e=false → e.2*f e.1=0) :
    linear f (fs.filter p)=linear f fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    have h := ih (fun x hx => vanish x (by simp [hx]))
    cases ep : p e
    · simp [ep,linear,h,vanish e (by simp) ep]
    · simp [ep,linear,h]

def Aligned (rs : List Row) (fs : Frontier) : Prop :=
  ∀ e∈fs, e.1.length=rs.length

theorem add_key {e a : Entry} {fs : Frontier} (h : a∈addEntry e fs) :
    a.1=e.1 ∨ ∃ b∈fs, a.1=b.1 := by
  induction fs with
  | nil =>
    simp [addEntry] at h
    exact Or.inl (congrArg Prod.fst h)
  | cons b bs ih =>
    unfold addEntry at h
    split at h
    next same =>
      rcases List.mem_cons.mp h with eq | hm
      · exact Or.inl ((congrArg Prod.fst eq).trans same)
      · exact Or.inr ⟨a,by simp [hm],rfl⟩
    next diff =>
      rcases List.mem_cons.mp h with eq | hm
      · exact Or.inr ⟨b,by simp,congrArg Prod.fst eq⟩
      · rcases ih hm with eq | ⟨c,hc,eq⟩
        · exact Or.inl eq
        · exact Or.inr ⟨c,by simp [hc],eq⟩

theorem consolidate_key {a : Entry} {fs : Frontier} (h : a∈consolidate fs) :
    ∃ b∈fs, a.1=b.1 := by
  induction fs generalizing a with
  | nil => contradiction
  | cons e es ih =>
    rcases add_key h with eq | ⟨b,hb,eq⟩
    · exact ⟨e,by simp,eq⟩
    · obtain ⟨c,hc,ec⟩ := ih hb
      exact ⟨c,by simp [hc],eq.trans ec⟩

theorem consolidate_aligned {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    Aligned rs (consolidate fs) := by
  intro e he
  obtain ⟨b,hb,eq⟩ := consolidate_key he
  rw [eq,h b hb]

theorem compact_aligned {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    Aligned rs (compact fs) := fun e he => consolidate_aligned h e (List.mem_filter.mp he).1

theorem compact_fast (m : Nat) (rs : List Row) (fs : Frontier) :
    linear (fast m rs) (compact fs)=linear (fast m rs) fs := by
  unfold compact
  rw [linear_filter,consolidate_linear]
  intro e he no
  by_cases z : e.2=0
  · simp [z]
  · have b : blocked e.1=true := by
      cases h : blocked e.1 <;> simp_all [liveEntry]
    cases m <;> simp [fast,b]

def rawAdvance (rs : List Row) (fs : Frontier) : Frontier :=
  fs.flatMap fun e => [e,(restrictDomains rs e.1,-e.2)]

def advance (rs : List Row) (fs : Frontier) : Frontier :=
  compact (rawAdvance rs fs)

theorem fast_split {m : Nat} {rs : List Row} {ds : List Domain}
    (rect : Rectangular (m+1) rs) (len : ds.length=rs.length) :
    fast (m+1) rs ds=fast m (rs.map cutRow) ds-fast m (rs.map cutRow) (restrictDomains rs ds) := by
  rw [fast_exact rect len,fast_exact (cut_rect rect) (by simpa using len),
    fast_exact (cut_rect rect) (by simpa using restricted_length rs ds len)]
  simp only [signed]
  rw [signed_congr m (fun s _ => weighted_step rect len false s),
    signed_congr m (fun s _ => weighted_step rect len true s)]
  rfl

theorem raw_aligned {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    Aligned (rs.map cutRow) (rawAdvance rs fs) := by
  intro e he
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · simpa using h e ha
  · simpa using restricted_length rs a.1 (h a ha)

theorem advance_aligned {rs : List Row} {fs : Frontier} (h : Aligned rs fs) :
    Aligned (rs.map cutRow) (advance rs fs) := compact_aligned (raw_aligned h)

theorem raw_eval {m : Nat} {rs : List Row} {fs : Frontier}
    (rect : Rectangular (m+1) rs) (h : Aligned rs fs) :
    linear (fast m (rs.map cutRow)) (rawAdvance rs fs)=linear (fast (m+1) rs) fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    have len := h e (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    change e.2*fast m (rs.map cutRow) e.1+
      (-e.2*fast m (rs.map cutRow) (restrictDomains rs e.1)+
        linear (fast m (rs.map cutRow)) (rawAdvance rs es))=_
    rw [tail,linear,fast_split rect len,Int.mul_sub,Int.neg_mul]
    omega

theorem advance_eval {m : Nat} {rs : List Row} {fs : Frontier}
    (rect : Rectangular (m+1) rs) (h : Aligned rs fs) :
    linear (fast m (rs.map cutRow)) (advance rs fs)=linear (fast (m+1) rs) fs := by
  rw [advance,compact_fast]
  exact raw_eval rect h

def frontierRun : Nat → List Row → Frontier → Int
  | 0,_,fs => linear domainWeight fs
  | m+1,rs,fs => frontierRun m (rs.map cutRow) (advance rs fs)

theorem zero_fast_weight (ds : List Domain) : fast 0 [] ds=domainWeight ds := by
  unfold fast
  split
  · rename_i h
    induction ds with
    | nil => contradiction
    | cons d ds ih =>
      have e : (!d.1 && !d.2)=true ∨ blocked ds=true := by
        simpa only [blocked,List.any_cons,Bool.or_eq_true] using h
      change 0=(indicator d.1+indicator d.2)*domainWeight ds
      rcases e with he | he
      · have e : d.1=false ∧ d.2=false := by simpa using he
        simp [e,indicator]
      · rw [←ih he,Int.mul_zero]
  · rfl

theorem fast_zero_weight (rs : List Row) (ds : List Domain) :
    fast 0 rs ds=domainWeight ds := zero_fast_weight ds

theorem frontier_exact {m : Nat} {rs : List Row} {fs : Frontier}
    (rect : Rectangular m rs) (h : Aligned rs fs) :
    frontierRun m rs fs=linear (fast m rs) fs := by
  induction m generalizing rs fs with
  | zero => simp [frontierRun,show fast 0 rs=domainWeight from funext (fast_zero_weight rs)]
  | succ m ih =>
    rw [frontierRun,ih (cut_rect rect) (advance_aligned h),advance_eval rect h]

def frontierCount (m : Nat) (rs : List Row) : Int :=
  frontierRun m rs [(fullDomains rs,1)]

theorem frontier_count_exact {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    frontierCount m rs=fastCount m rs := by
  rw [frontierCount,frontier_exact rect]
  · simp [linear,fastCount]
  · simp [Aligned,fullDomains]

theorem frontier_cnf (f : Formula) :
    0<frontierCount f.length (compile f (canonicalOrder f)) ↔ Satisfiable f := by
  rw [frontier_count_exact (compile_rectangular f _)]
  exact fastCount_cnf f

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
