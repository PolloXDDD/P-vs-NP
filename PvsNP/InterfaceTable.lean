import PvsNP.ParityProjection

/-! Finite interface relations. Their rows describe only the boundary
variables of a piece, not its entire internal assignment space. -/
set_option autoImplicit false
namespace PvsNP.CNF.InterfaceTable
open ParityProjection (words words_length)
open VariableElimination (override)
open Residual (satisfies)

def AgreeOn (s : List Nat) (a b : Nat → Bool) : Prop :=
  ∀ i ∈ s, a i=b i

def decode : List Nat → Bits → Nat → Bool
  | i::s,b::w => fun j => if j=i then b else decode s w j
  | _,_ => fun _ => false

theorem decode_map (s : List Nat) (a : Nat → Bool) :
    AgreeOn s (decode s (s.map a)) a := by
  induction s with
  | nil => simp [AgreeOn]
  | cons i s ih =>
    intro j h
    by_cases e : j=i
    · subst j; simp [decode]
    · have hs : j∈s := by simpa [e] using h
      simp [decode,e,ih j hs]

theorem map_agree {s : List Nat} {a b : Nat → Bool} (h : AgreeOn s a b) :
    s.map a=s.map b := by
  apply List.map_congr_left
  exact h

theorem mem_words (w : Bits) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    cases b <;> simp [words,ih]

structure Table where
  scope : List Nat
  rows : List Bits

def Table.accepts (t : Table) (a : Nat → Bool) : Bool :=
  t.rows.contains (t.scope.map a)

theorem accepts_congr {t : Table} {a b : Nat → Bool}
    (h : AgreeOn t.scope a b) : t.accepts a=t.accepts b := by
  simp [Table.accepts,map_agree h]

def tabulate (s : List Nat) (p : (Nat → Bool) → Bool) : Table :=
  ⟨s,(words s.length).filter fun w => p (decode s w)⟩

theorem tabulate_exact (s : List Nat) (p : (Nat → Bool) → Bool)
    (locality : ∀ a b, AgreeOn s a b → p a=p b) (a : Nat → Bool) :
    (tabulate s p).accepts a=p a := by
  have hw : s.map a ∈ words s.length := by
    simpa using mem_words (s.map a)
  have eq := locality _ _ (decode_map s a)
  simp [tabulate,Table.accepts,hw,eq]

theorem tabulate_rows (s : List Nat) (p : (Nat → Bool) → Bool) :
    (tabulate s p).rows.length≤2^s.length := by
  unfold tabulate
  rw [← words_length]
  exact List.length_filter_le ..

theorem tabulate_nodup (s : List Nat) (p : (Nat → Bool) → Bool) :
    (tabulate s p).rows.Nodup := by
  exact (ParityProjection.words_nodup _).filter _

def scopes (ts : List Table) : List Nat :=
  (ts.flatMap Table.scope).eraseDups

theorem mem_scopes {ts : List Table} {i : Nat} :
    i∈scopes ts ↔ ∃ t∈ts, i∈t.scope := by
  simp [scopes]

def all (ts : List Table) (a : Nat → Bool) : Bool :=
  ts.all (fun t => t.accepts a)

theorem all_congr {ts : List Table} {a b : Nat → Bool}
    (h : AgreeOn (scopes ts) a b) : all ts a=all ts b := by
  apply Bool.eq_iff_iff.mpr
  simp only [all,List.all_eq_true]
  constructor <;> intro ha t ht
  · rw [← accepts_congr (fun i hi => h i (mem_scopes.mpr ⟨t,ht,hi⟩))]
    exact ha t ht
  · rw [accepts_congr (fun i hi => h i (mem_scopes.mpr ⟨t,ht,hi⟩))]
    exact ha t ht

theorem all_append (ts us : List Table) (a : Nat → Bool) :
    all (ts++us) a=(all ts a && all us a) := by
  simp [all]

def join (ts : List Table) : Table := tabulate (scopes ts) (all ts)

theorem join_exact (ts : List Table) (a : Nat → Bool) :
    (join ts).accepts a=all ts a :=
  tabulate_exact _ _ (fun _ _ h => all_congr h) _

def boundary (x : Nat) (ts : List Table) : List Nat :=
  (scopes ts).filter (· != x)

def project (x : Nat) (ts : List Table) : Table :=
  tabulate (boundary x ts) fun a =>
    all ts (override a x false) || all ts (override a x true)

theorem extend_agree {x : Nat} {ts : List Table} {a b : Nat → Bool}
    (h : AgreeOn (boundary x ts) a b) (v : Bool) :
    AgreeOn (scopes ts) (override a x v) (override b x v) := by
  intro i hi
  by_cases e : i=x
  · simp [override,e]
  · simp [override,e,h i (List.mem_filter.mpr ⟨hi,by simp [e]⟩)]

theorem project_exact (x : Nat) (ts : List Table) (a : Nat → Bool) :
    (project x ts).accepts a =
      (all ts (override a x false) || all ts (override a x true)) := by
  apply tabulate_exact
  intro a b h
  rw [all_congr (extend_agree h false),all_congr (extend_agree h true)]

theorem project_rows (x : Nat) (ts : List Table) :
    (project x ts).rows.length≤2^(boundary x ts).length :=
  tabulate_rows _ _

theorem project_scope {x : Nat} {ts : List Table} {i : Nat}
    (h : i∈(project x ts).scope) : i∈scopes ts ∧ i≠x := by
  simpa [project,tabulate,boundary] using h

def bucket (x : Nat) (ts : List Table) : List Table :=
  ts.filter (fun t => t.scope.contains x)

def outside (x : Nat) (ts : List Table) : List Table :=
  ts.filter (fun t => !(t.scope.contains x))

def step (x : Nat) (ts : List Table) : List Table :=
  project x (bucket x ts) :: outside x ts

theorem split_all (x : Nat) (ts : List Table) (a : Nat → Bool) :
    all ts a=(all (bucket x ts) a && all (outside x ts) a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [all,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro h
    exact ⟨fun t ht => h t (List.mem_filter.mp ht).1,
      fun t ht => h t (List.mem_filter.mp ht).1⟩
  · rintro ⟨hb,ho⟩ t ht
    cases e : t.scope.contains x with
    | true => exact hb t (List.mem_filter.mpr ⟨ht,e⟩)
    | false => exact ho t (List.mem_filter.mpr ⟨ht,by change (!t.scope.contains x) = true; rw [e]; rfl⟩)

theorem outside_unchanged (x : Nat) (ts : List Table)
    (a : Nat → Bool) (v : Bool) :
    all (outside x ts) (override a x v)=all (outside x ts) a := by
  apply all_congr
  intro i hi
  obtain ⟨t,ht,hi⟩ := mem_scopes.mp hi
  have no : x∉t.scope := by simpa [outside] using (List.mem_filter.mp ht).2
  have ne : i≠x := fun e => no (e ▸ hi)
  simp [override,ne]

theorem step_exact (x : Nat) (ts : List Table) (a : Nat → Bool) :
    all (step x ts) a =
      (all ts (override a x false) || all ts (override a x true)) := by
  change ((project x (bucket x ts)).accepts a && all (outside x ts) a)=_
  rw [project_exact,split_all x ts (override a x false),
    split_all x ts (override a x true),outside_unchanged,outside_unchanged]
  cases all (bucket x ts) (override a x false) <;>
    cases all (bucket x ts) (override a x true) <;>
    cases all (outside x ts) a <;> rfl

theorem step_scope {x : Nat} {ts : List Table} {i : Nat}
    (h : i∈scopes (step x ts)) : i∈scopes ts ∧ i≠x := by
  obtain ⟨t,ht,hi⟩ := mem_scopes.mp h
  rcases List.mem_cons.mp ht with eq | ho
  · subst t
    obtain ⟨hm,ne⟩ := project_scope hi
    obtain ⟨u,hu,hu'⟩ := mem_scopes.mp hm
    exact ⟨mem_scopes.mpr ⟨u,(List.mem_filter.mp hu).1,hu'⟩,ne⟩
  · obtain ⟨orig,no⟩ := List.mem_filter.mp ho
    have n : x∉t.scope := by simpa using no
    exact ⟨mem_scopes.mpr ⟨t,orig,hi⟩,fun e => n (e ▸ hi)⟩

def satisfiable (ts : List Table) : Prop := ∃ a, all ts a=true

theorem step_sat (x : Nat) (ts : List Table) :
    satisfiable (step x ts) ↔ satisfiable ts := by
  constructor
  · rintro ⟨a,h⟩
    rw [step_exact,Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨override a x false,h⟩) (fun h => ⟨override a x true,h⟩)
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    rw [step_exact,Bool.or_eq_true]
    have same : override a x (a x)=a := by
      funext i
      by_cases e : i=x <;> simp [override,e]
    cases e : a x
    · exact .inl (by simpa [e] using (congrArg (all ts) same).trans h)
    · exact .inr (by simpa [e] using (congrArg (all ts) same).trans h)

def eliminate : List Nat → List Table → List Table
  | [],ts => ts
  | x::xs,ts => eliminate xs (step x ts)

theorem eliminate_sat (xs : List Nat) (ts : List Table) :
    satisfiable (eliminate xs ts) ↔ satisfiable ts := by
  induction xs generalizing ts with
  | nil => rfl
  | cons x xs ih => exact (ih (step x ts)).trans (step_sat x ts)

theorem eliminate_scope {xs : List Nat} {ts : List Table} {i : Nat}
    (h : i∈scopes (eliminate xs ts)) : i∈scopes ts ∧ i∉xs := by
  induction xs generalizing ts with
  | nil => exact ⟨h,by simp⟩
  | cons x xs ih =>
    obtain ⟨ht,hn⟩ := ih h
    obtain ⟨ho,hx⟩ := step_scope ht
    exact ⟨ho,by simp [hx,hn]⟩

def decideTables (ts : List Table) : Bool :=
  all (eliminate (scopes ts) ts) (fun _ => false)

theorem decideTables_correct (ts : List Table) :
    decideTables ts=true ↔ satisfiable ts := by
  rw [← eliminate_sat (scopes ts) ts]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨a,h⟩
    unfold decideTables
    rw [all_congr (b := a) (fun i hi => False.elim ((eliminate_scope hi).2 (eliminate_scope hi).1))]
    exact h

end PvsNP.CNF.InterfaceTable
