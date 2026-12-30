import PvsNP.SignedProjectBounds

/-! Quotient domain states by permutations of variables with identical
remaining coverage rows. A histogram records multiplicities of the four
Boolean domains, including the empty domain for exact zero handling. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

structure Histogram where
  empty : Nat
  onlyFalse : Nat
  onlyTrue : Nat
  both : Nat
  deriving DecidableEq, Repr

def Histogram.size (h : Histogram) : Nat := h.empty+h.onlyFalse+h.onlyTrue+h.both

def Histogram.add (a b : Histogram) : Histogram :=
  ⟨a.empty+b.empty,a.onlyFalse+b.onlyFalse,a.onlyTrue+b.onlyTrue,a.both+b.both⟩

def Histogram.single (d : Domain) : Histogram :=
  match d with
  | (false,false) => ⟨1,0,0,0⟩
  | (true,false) => ⟨0,1,0,0⟩
  | (false,true) => ⟨0,0,1,0⟩
  | (true,true) => ⟨0,0,0,1⟩

def Histogram.value (h : Histogram) (x y : Int) : Int :=
  (0:Int)^h.empty*x^h.onlyFalse*y^h.onlyTrue*(x+y)^h.both

theorem hist_add_value (a b : Histogram) (x y : Int) :
    (a.add b).value x y=a.value x y*b.value x y := by
  simp only [Histogram.add,Histogram.value,Int.pow_add]
  ac_rfl

theorem hist_single_value (d : Domain) (a b : Bool) :
    (Histogram.single d).value (indicator a) (indicator b)=
      indicator (d.1 && a)+indicator (d.2 && b) := by
  obtain ⟨x,y⟩ := d
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem hist_size_add (a b : Histogram) : (a.add b).size=a.size+b.size := by
  simp only [Histogram.size,Histogram.add]
  omega

def Histogram.restrict (h : Histogram) (x y : Bool) : Histogram :=
  match x,y with
  | false,false => h
  | true,false => ⟨h.empty+h.onlyFalse,0,h.onlyTrue+h.both,0⟩
  | false,true => ⟨h.empty+h.onlyTrue,h.onlyFalse+h.both,0,0⟩
  | true,true => ⟨h.size,0,0,0⟩

theorem hist_restrict_size (h : Histogram) (a b : Bool) :
    (h.restrict a b).size=h.size := by
  cases a <;> cases b <;> simp [Histogram.restrict,Histogram.size] <;> omega

theorem hist_restrict_value (h : Histogram) (x y a b : Bool) :
    (h.restrict x y).value (indicator a) (indicator b)=
      h.value (indicator (!x && a)) (indicator (!y && b)) := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [Histogram.restrict,Histogram.value,Histogram.size,indicator,Int.pow_add] <;> ac_rfl

abbrev Group := Row × Histogram
abbrev Groups := List Group

def groupValue (g : Group) (s : Bits) : Int :=
  g.2.value (indicator (disjoint g.1.1 s)) (indicator (disjoint g.1.2 s))

def groupEvent (gs : Groups) (s : Bits) : Int :=
  (gs.map (fun g => groupValue g s)).prod

def addGroup (g : Group) : Groups → Groups
  | [] => [g]
  | a::as => if a.1=g.1 then (a.1,a.2.add g.2)::as else a::addGroup g as

def mergeGroups : Groups → Groups
  | [] => []
  | g::gs => addGroup g (mergeGroups gs)

theorem add_group_value (g : Group) (gs : Groups) (s : Bits) :
    groupEvent (addGroup g gs) s=groupValue g s*groupEvent gs s := by
  induction gs with
  | nil => simp [addGroup,groupEvent]
  | cons a as ih =>
    unfold addGroup
    split
    next eq =>
      simp only [groupEvent,List.map_cons,List.prod_cons,groupValue,hist_add_value,eq]
      ac_rfl
    next ne =>
      change groupValue a s*groupEvent (addGroup g as) s=
        groupValue g s*(groupValue a s*groupEvent as s)
      rw [ih]
      ac_rfl

theorem merge_group_value (gs : Groups) (s : Bits) :
    groupEvent (mergeGroups gs) s=groupEvent gs s := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [mergeGroups,add_group_value,ih]
    rfl

def groupRows (rs : List Row) (ds : List Domain) : Groups :=
  mergeGroups (List.zipWith (fun r d => (r,Histogram.single d)) rs ds)

theorem raw_group_event (rs : List Row) (ds : List Domain) (s : Bits) :
    groupEvent (List.zipWith (fun r d => (r,Histogram.single d)) rs ds) s=
      weightedEvent rs ds s := by
  induction rs generalizing ds with
  | nil => rfl
  | cons r rs ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      change groupValue (r,Histogram.single d) s*
        groupEvent (List.zipWith (fun r d => (r,Histogram.single d)) rs ds) s=
        (indicator (d.1 && disjoint r.1 s)+indicator (d.2 && disjoint r.2 s))*
          weightedEvent rs ds s
      rw [ih,groupValue,hist_single_value]

theorem group_rows_exact (rs : List Row) (ds : List Domain) (s : Bits) :
    groupEvent (groupRows rs ds) s=weightedEvent rs ds s := by
  rw [groupRows,merge_group_value,raw_group_event]

def GroupRect (m : Nat) (gs : Groups) : Prop :=
  ∀ g∈gs, g.1.1.length=m ∧ g.1.2.length=m

theorem add_group_key {g a : Group} {gs : Groups} (h : a∈addGroup g gs) :
    a.1=g.1 ∨ ∃ b∈gs, a.1=b.1 := by
  induction gs with
  | nil =>
    simp [addGroup] at h
    exact Or.inl (congrArg Prod.fst h)
  | cons b bs ih =>
    unfold addGroup at h
    split at h
    next eq =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inl ((congrArg Prod.fst e).trans eq)
      · exact Or.inr ⟨a,by simp [hm],rfl⟩
    next ne =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inr ⟨b,by simp,congrArg Prod.fst e⟩
      · rcases ih hm with e | ⟨c,hc,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨c,by simp [hc],e⟩

theorem merge_group_key {a : Group} {gs : Groups} (h : a∈mergeGroups gs) :
    ∃ b∈gs, a.1=b.1 := by
  induction gs generalizing a with
  | nil => contradiction
  | cons g gs ih =>
    rcases add_group_key h with eq | ⟨b,hb,e⟩
    · exact ⟨g,by simp,eq⟩
    · obtain ⟨c,hc,ec⟩ := ih hb
      exact ⟨c,by simp [hc],e.trans ec⟩

theorem merge_group_rect {m : Nat} {gs : Groups} (h : GroupRect m gs) :
    GroupRect m (mergeGroups gs) := by
  intro a ha
  obtain ⟨b,hb,e⟩ := merge_group_key ha
  rw [e]
  exact h b hb

theorem group_rows_rect {m : Nat} {rs : List Row} (h : Rectangular m rs) (ds : List Domain) :
    GroupRect m (groupRows rs ds) := by
  apply merge_group_rect
  intro g hg
  induction rs generalizing ds with
  | nil => contradiction
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [List.zipWith_cons_cons,List.mem_cons] at hg
      rcases hg with rfl | ht
      · exact h r (by simp)
      · exact ih (fun a ha => h a (by simp [ha])) ds ht

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
