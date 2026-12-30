import PvsNP.SignedProject

/-! A domain is initially full. Only rows observed by a consumed
clause may change; rows with no remaining occurrence are projected.
The true boundary is the intersection of past and future supports. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def observed (r : Row) : Bool := r.1.headD false || r.2.headD false

def mark (rs : List Row) (flags : Bits) : Bits :=
  List.zipWith (fun r b => observed r || b) rs flags

def Fixed : Bits → List Domain → Prop
  | b::bs,d::ds => (b=true ∨ d=(true,true)) ∧ Fixed bs ds
  | [],[] => True
  | _,_ => False

theorem fixed_length {flags : Bits} {ds : List Domain} (h : Fixed flags ds) :
    flags.length=ds.length := by
  induction flags generalizing ds with
  | nil => cases ds <;> simp_all [Fixed]
  | cons b bs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds => exact congrArg Nat.succ (ih h.2)

theorem fixed_full (n : Nat) :
    Fixed (List.replicate n false) (List.replicate n (true,true)) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨Or.inr rfl,ih⟩

theorem fixed_mark {rs : List Row} {flags : Bits} {ds : List Domain}
    (h : Fixed flags ds) (len : ds.length=rs.length) :
    Fixed (mark rs flags) ds ∧ Fixed (mark rs flags) (restrictDomains rs ds) := by
  induction rs generalizing flags ds with
  | nil =>
    cases ds with
    | nil => cases flags <;> simp_all [Fixed,mark,restrictDomains]
    | cons d ds => simp at len
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      cases flags with
      | nil => contradiction
      | cons b bs =>
        have ⟨a,c⟩ := ih h.2 (by simpa using len)
        change Fixed ((observed r || b)::mark rs bs) (d::ds) ∧
          Fixed ((observed r || b)::mark rs bs) (restrictDomain r d::restrictDomains rs ds)
        refine ⟨⟨?_,a⟩,⟨?_,c⟩⟩
        · rcases h.1 with hb | hd
          · exact Or.inl (by simp [hb])
          · exact Or.inr hd
        · cases e : observed r
          · rcases h.1 with hb | hd
            · exact Or.inl (by simp [hb])
            · have bits : r.1.headD false=false ∧ r.2.headD false=false := by
                unfold observed at e
                cases x : r.1.headD false <;> cases y : r.2.headD false <;> simp_all
              exact Or.inr (by rw [hd]; change (true && !r.1.headD false,true && !r.2.headD false)=(true,true); simp only [bits.1,bits.2,Bool.not_false,Bool.and_true])
          · exact Or.inl (by simp)

def keepFlags : List Row → Bits → Bits
  | r::rs,b::bs => if inactive r then keepFlags rs bs else b::keepFlags rs bs
  | _,_ => []

theorem fixed_keep {rs : List Row} {flags : Bits} {ds : List Domain}
    (h : Fixed flags ds) (len : ds.length=rs.length) :
    Fixed (keepFlags rs flags) (keepDomains rs ds) := by
  induction rs generalizing flags ds with
  | nil =>
    cases ds with
    | nil => cases flags <;> simp_all [Fixed,keepFlags,keepDomains]
    | cons d ds => simp at len
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      cases flags with
      | nil => contradiction
      | cons b bs =>
        have t := ih h.2 (by simpa using len)
        cases e : inactive r
        · simpa [keepDomains,keepFlags,e,Fixed] using And.intro h.1 t
        · simpa [keepDomains,keepFlags,e] using t

def FixedFront (flags : Bits) (fs : Frontier) : Prop :=
  ∀ e∈fs, Fixed flags e.1

theorem compact_fixed {flags : Bits} {fs : Frontier} (h : FixedFront flags fs) :
    FixedFront flags (compact fs) := by
  intro e he
  obtain ⟨a,ha,eq⟩ := consolidate_key (List.mem_filter.mp he).1
  rw [eq]
  exact h a ha

theorem advance_fixed {rs : List Row} {flags : Bits} {fs : Frontier}
    (h : FixedFront flags fs) (len : Aligned rs fs) :
    FixedFront (mark rs flags) (advance rs fs) := by
  apply compact_fixed
  intro e he
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  have t := fixed_mark (h a ha) (len a ha)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact t.1
  · exact t.2

theorem project_fixed {rs : List Row} {flags : Bits} {fs : Frontier}
    (h : FixedFront flags fs) (len : Aligned rs fs) :
    FixedFront (keepFlags rs flags) (project rs fs) := by
  apply compact_fixed
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact fixed_keep (h a ha) (len a ha)

def boundaryWords : Bits → List (List Domain)
  | [] => [[]]
  | false::bs => (boundaryWords bs).map ((true,true)::·)
  | true::bs => (boundaryWords bs).map ((true,false)::·)++
      (boundaryWords bs).map ((false,true)::·)++
      (boundaryWords bs).map ((true,true)::·)

theorem boundaryWords_length (flags : Bits) :
    (boundaryWords flags).length=3^(flags.count true) := by
  induction flags with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [boundaryWords,ih,Nat.pow_succ] <;> omega

theorem boundaryWords_mem {flags : Bits} {ds : List Domain}
    (h : Fixed flags ds) (live : blocked ds=false) : ds∈boundaryWords flags := by
  induction flags generalizing ds with
  | nil => cases ds <;> simp_all [Fixed,boundaryWords]
  | cons b bs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have bl : blocked ds=false := by
        change (!d.1 && !d.2 || blocked ds)=false at live
        cases e : blocked ds <;> simp_all
      have mem := ih h.2 bl
      cases b
      · have eq : d=(true,true) := h.1.resolve_left (by decide)
        simp [boundaryWords,eq,mem]
      · obtain ⟨x,y⟩ := d
        cases x <;> cases y <;> simp_all [boundaryWords,blocked]

theorem boundary_bound {flags : Bits} {fs : Frontier}
    (h : FixedFront flags fs) (u : UniqueKeys fs)
    (live : ∀ e∈fs, blocked e.1=false) :
    fs.length≤3^(flags.count true) := by
  have nd : (fs.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact u
  have sub : fs.map Prod.fst ⊆ boundaryWords flags := by
    intro ds hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact boundaryWords_mem (h e he) (live e he)
  simpa [boundaryWords_length] using nd.length_le_of_subset sub

abbrev State := List Row × Bits × Frontier

def initial (rs : List Row) : State :=
  (keepRows rs,keepFlags rs (List.replicate rs.length false),
    project rs [(fullDomains rs,1)])

def progress (s : State) : State :=
  let rs := s.1
  let tail := rs.map cutRow
  (keepRows tail,keepFlags tail (mark rs s.2.1),project tail (advance rs s.2.2))

def Valid (s : State) : Prop :=
  Aligned s.1 s.2.2 ∧ FixedFront s.2.1 s.2.2 ∧ UniqueKeys s.2.2 ∧
    (∀ e∈s.2.2, blocked e.1=false)

theorem initial_valid (rs : List Row) : Valid (initial rs) := by
  have al : Aligned rs [(fullDomains rs,1)] := by simp [Aligned,fullDomains]
  have fx : FixedFront (List.replicate rs.length false) [(fullDomains rs,1)] := by
    intro e he
    simp at he
    subst e
    exact fixed_full _
  exact ⟨project_aligned al,project_fixed fx al,compact_unique _,fun _ he => (compact_live he).2⟩

theorem progress_valid {s : State} (h : Valid s) : Valid (progress s) := by
  have al := advance_aligned h.1
  have fx := advance_fixed h.2.1 h.1
  exact ⟨project_aligned al,project_fixed fx al,compact_unique _,fun _ he => (compact_live he).2⟩

def atStage (rs : List Row) : Nat → State
  | 0 => initial rs
  | k+1 => progress (atStage rs k)

theorem stage_valid (rs : List Row) (k : Nat) : Valid (atStage rs k) := by
  induction k with
  | zero => exact initial_valid rs
  | succ k ih => exact progress_valid ih

theorem stage_boundary_bound (rs : List Row) (k : Nat) :
    (atStage rs k).2.2.length≤3^((atStage rs k).2.1.count true) := by
  have v := stage_valid rs k
  exact boundary_bound v.2.1 v.2.2.1 v.2.2.2

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

theorem progress_eval {m : Nat} {s : State}
    (rect : Rectangular (m+1) s.1) (h : Valid s) :
    linear (fast m (progress s).1) (progress s).2.2=
      linear (fast (m+1) s.1) s.2.2 := by
  exact (project_eval (cut_rect rect) (advance_aligned h.1)).trans (advance_eval rect h.1)

theorem stage_rect {m : Nat} {rs : List Row} (rect : Rectangular m rs)
    (k : Nat) (h : k≤m) : Rectangular (m-k) (atStage rs k).1 := by
  induction k with
  | zero => simpa [atStage,initial] using keep_rect rect
  | succ k ih =>
    have p := ih (by omega)
    have eq : m-k=(m-(k+1))+1 := by omega
    rw [eq] at p
    exact keep_rect (cut_rect p)

theorem stage_eval {m : Nat} {rs : List Row} (rect : Rectangular m rs)
    (k : Nat) (h : k≤m) :
    linear (fast (m-k) (atStage rs k).1) (atStage rs k).2.2=fastCount m rs := by
  induction k with
  | zero =>
    change linear (fast m (keepRows rs)) (project rs [(fullDomains rs,1)])=_
    have al : Aligned rs [(fullDomains rs,1)] := by simp [Aligned,fullDomains]
    rw [project_eval rect al]
    simp [linear,fastCount]
  | succ k ih =>
    have p := stage_rect rect k (by omega)
    have eq : m-k=(m-(k+1))+1 := by omega
    rw [eq] at p
    have v := progress_eval p (stage_valid rs k)
    rw [←eq] at v
    exact v.trans (ih (by omega))

theorem stage_final {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    linear domainWeight (atStage rs m).2.2=fastCount m rs := by
  have h := stage_eval rect m (Nat.le_refl _)
  simpa [show fast 0 (atStage rs m).1=domainWeight from funext (fast_zero_weight _)] using h

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
