import PvsNP.ResolutionWidth
import PvsNP.AffineCertificate
import PvsNP.ResolutionComplete

/-! A Tseitin contradiction on an undirected finite loopless graph.
Edges have unique numeric identifiers (parallel edges are allowed).
The ordinary CNF uses no extension variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth
open VariableElimination (holds override)
open ParityProjection (parity)
open Residual (satisfies)

structure Graph where
  vertices : List Nat
  edges : List Nat
  left : Nat → Nat
  right : Nat → Nat
  charge : Nat → Bool

def Graph.Valid (g : Graph) : Prop :=
  g.vertices.Nodup ∧ g.edges.Nodup ∧
    ∀ e∈g.edges, g.left e∈g.vertices ∧ g.right e∈g.vertices ∧ g.left e≠g.right e

def Graph.incident (g : Graph) (v e : Nat) : Bool :=
  (g.left e==v) || (g.right e==v)

def Graph.incidence (g : Graph) (v : Nat) : List Nat :=
  g.edges.filter (g.incident v)

def Graph.constraint (g : Graph) (v : Nat) (a : Nat → Bool) : Prop :=
  parity ((g.incidence v).map a)=g.charge v

def Graph.formula (g : Graph) : Formula :=
  g.vertices.flatMap fun v => Affine.parityCNF (g.incidence v) (g.charge v)

def Graph.boundary (g : Graph) (s : List Nat) : List Nat :=
  g.edges.filter fun e => s.contains (g.left e) != s.contains (g.right e)

def Graph.Connected (g : Graph) : Prop :=
  ∀ s : List Nat, s.Nodup → s ⊆ g.vertices →
    0<s.length → s.length<g.vertices.length → ∃ e, e∈g.boundary s

theorem graph_formula_exact (g : Graph) (a : Nat → Bool) :
    satisfies a g.formula ↔ ∀ v∈g.vertices, g.constraint v a := by
  constructor
  · intro h v hv
    apply (Affine.parity_cnf_exact _ _ _).mp
    intro c hc
    exact h c (List.mem_flatMap.mpr ⟨v,hv,hc⟩)
  · intro h c hc
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hc
    exact (Affine.parity_cnf_exact _ _ _).mpr (h v hv) c mem

theorem graph_initial (g : Graph) {k : Nat} (hk : 1≤k) :
    ∀ c∈g.formula, Short g.constraint g.vertices k c := by
  intro c hc
  obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hc
  refine ⟨[v],by simpa,by simpa,?_⟩
  intro a ha
  exact (Affine.parity_cnf_exact _ _ _).mpr (ha v (by simp)) c mem

theorem parity_override_absent (is : List Nat) (a : Nat → Bool) (e : Nat)
    (h : e∉is) :
    parity (is.map (override a e (!a e)))=parity (is.map a) := by
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [override,show x≠e from fun eq => h (eq ▸ hx)]

theorem parity_override_present (is : List Nat) (a : Nat → Bool) (e : Nat)
    (nd : is.Nodup) (h : e∈is) :
    parity (is.map (override a e (!a e)))=!(parity (is.map a)) := by
  induction is with
  | nil => simp at h
  | cons v vs ih =>
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl|ht
    · simp only [List.map_cons,parity]
      rw [parity_override_absent _ _ _ nv]
      simp [override]
    · have ne : v≠e := fun eq => nv (eq.symm ▸ ht)
      simp only [List.map_cons,parity]
      rw [ih nd ht]
      simp [override,ne]

theorem boundary_spec {g : Graph} {s : List Nat} {e : Nat}
    (h : e∈g.boundary s) :
    e∈g.edges ∧
      ((g.left e∈s ∧ g.right e∉s) ∨ (g.right e∈s ∧ g.left e∉s)) := by
  obtain ⟨mem,cross⟩ := List.mem_filter.mp h
  refine ⟨mem,?_⟩
  cases l : s.contains (g.left e) <;> cases r : s.contains (g.right e) <;>
    simp_all

theorem incidence_mem {g : Graph} {v e : Nat} :
    e∈g.incidence v ↔ e∈g.edges ∧ (g.left e=v ∨ g.right e=v) := by
  simp [Graph.incidence,Graph.incident]

theorem boundary_repair {g : Graph} (valid : g.Valid) {s : List Nat}
    {e : Nat} (he : e∈g.boundary s) :
    ∃ v∈s, Exposed g.constraint s v e := by
  obtain ⟨mem,cross⟩ := boundary_spec he
  have repairAt (v w : Nat) (hw : w∉s)
      (ends : g.left e=v ∧ g.right e=w ∨ g.left e=w ∧ g.right e=v) :
      Exposed g.constraint s v e := by
    intro a ha fail x hx
    by_cases eq : x=v
    · subst x
      have inc : e∈g.incidence v := incidence_mem.mpr ⟨mem,by
        rcases ends with h|h <;> simp [h.1,h.2]⟩
      unfold Graph.constraint at fail ⊢
      rw [parity_override_present (g.incidence v) a e (valid.2.1.filter _) inc]
      cases ep : parity ((g.incidence v).map a) <;> cases ec : g.charge v <;> simp_all
    · have notinc : e∉g.incidence x := by
        intro hi
        rcases ends with ⟨l,r⟩|⟨l,r⟩
        · rcases (incidence_mem.mp hi).2 with h|h
          · exact eq (h.symm.trans l)
          · exact hw (h.symm.trans r ▸ hx)
        · rcases (incidence_mem.mp hi).2 with h|h
          · exact hw (h.symm.trans l ▸ hx)
          · exact eq (h.symm.trans r)
      have old := ha x ((List.mem_erase_of_ne eq).mpr hx)
      unfold Graph.constraint at old ⊢
      rw [parity_override_absent _ _ _ notinc]
      exact old
  rcases cross with ⟨hl,hr⟩|⟨hr,hl⟩
  · exact ⟨_,hl,repairAt _ _ hr (.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨_,hr,repairAt _ _ hl (.inr ⟨rfl,rfl⟩)⟩

/-- Every proper subset of vertices of a connected graph is satisfiable,
for arbitrary charges: remove an exposed vertex, solve recursively,
then repair just that vertex through a boundary edge. -/
theorem proper_model {g : Graph} (valid : g.Valid) (conn : g.Connected)
    (s : List Nat) (nd : s.Nodup) (sub : s ⊆ g.vertices)
    (lt : s.length<g.vertices.length) :
    ∃ a : Nat → Bool, ∀ v∈s, g.constraint v a := by
  by_cases empty : s=[]
  · subst s
    exact ⟨fun _ => false,by simp⟩
  · have pos : 0<s.length := by
      cases s <;> simp_all
    obtain ⟨e,he⟩ := conn s nd sub pos lt
    obtain ⟨v,hv,rep⟩ := boundary_repair valid he
    have smaller : (s.erase v).length<s.length := by
      rw [List.length_erase_of_mem hv]; omega
    obtain ⟨a,ha⟩ := proper_model valid conn (s.erase v) (nd.erase _)
      (fun _ h => sub (List.mem_of_mem_erase h)) (by omega)
    by_cases ok : g.constraint v a
    · refine ⟨a,fun x hx => ?_⟩
      by_cases eq : x=v
      · simpa [eq] using ok
      · exact ha x ((List.mem_erase_of_ne eq).mpr hx)
    · exact ⟨override a e (!a e),rep a ha ok⟩
termination_by s.length

/-- Every verified refutation has a clause at least as wide as the
edge boundary of a proper, nontrivial balanced vertex collection. -/
theorem graph_refutation_width {g : Graph} (valid : g.Valid) (conn : g.Connected)
    {k : Nat} (hk : 1≤k) (large : 2*k<g.vertices.length)
    {ss : List ResolutionProof.Step} (h : ResolutionProof.verify g.formula ss=true) :
    ∃ t c s, ResolutionProof.run g.formula ss=some t ∧ c∈t ∧
      s.Nodup ∧ s ⊆ g.vertices ∧ k<s.length ∧ s.length≤2*k ∧
      (g.boundary s).length≤width c := by
  obtain ⟨t,runok,emp⟩ := (ResolutionProof.verify_iff _ _).mp h
  have no : ¬ Short g.constraint g.vertices k [] := by
    rintro ⟨s,sub,len,ent⟩
    obtain ⟨u,us,ul,ue,um⟩ := minimize ent
    have nd := critical_nodup (show Critical g.constraint u [] from ⟨ue,um⟩)
    obtain ⟨a,ha⟩ := proper_model valid conn u nd (fun _ h => sub (us h)) (by omega)
    simpa [holds] using ue a ha
  obtain ⟨c,hc,s,sub,lo,hi,crit⟩ := run_middle (graph_initial g hk) runok no emp
  exact ⟨t,c,s,runok,hc,critical_nodup crit,sub,lo,hi,
    exposed_width crit _ (valid.2.1.filter _) (fun _ he => boundary_repair valid he)⟩

theorem parity_map_xor {α : Type} (xs : List α) (f g : α → Bool) :
    parity (xs.map fun x => f x ^^ g x)=(parity (xs.map f) ^^ parity (xs.map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,parity,ih]
    cases f x <;> cases g x <;> cases parity (xs.map f) <;> cases parity (xs.map g) <;> rfl

theorem parity_false {α : Type} (xs : List α) : parity (xs.map fun _ => false)=false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [parity,ih]

theorem parity_filter {α : Type} (xs : List α) (p f : α → Bool) :
    parity ((xs.filter p).map f)=parity (xs.map fun x => p x && f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h,parity,ih]

theorem parity_mark_absent (xs : List Nat) (v : Nat) (h : v∉xs) :
    parity (xs.map fun x => v==x)=false := by
  rw [show (xs.map fun x => v==x)=(xs.map fun _ => false) by
    apply List.map_congr_left
    intro x hx
    simp [show v≠x from fun eq => h (eq.symm ▸ hx)]]
  exact parity_false xs

theorem parity_mark (xs : List Nat) (v : Nat) (nd : xs.Nodup) (h : v∈xs) :
    parity (xs.map fun x => v==x)=true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl|mem
    · simp [parity,parity_mark_absent _ _ no]
    · have ne : v≠x := fun eq => no (eq ▸ mem)
      simp [parity,ne,ih nd mem]

theorem parity_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    parity (xs.map fun x => parity (ys.map (f x))) =
      parity (ys.map fun y => parity (xs.map fun x => f x y)) := by
  induction xs with
  | nil => simp [parity,parity_false]
  | cons x xs ih =>
    simp only [List.map_cons,parity]
    rw [ih,parity_map_xor]

theorem edge_even {g : Graph} (valid : g.Valid) (e : Nat) (he : e∈g.edges)
    (a : Nat → Bool) :
    parity (g.vertices.map fun v => g.incident v e && a e)=false := by
  obtain ⟨hl,hr,ne⟩ := valid.2.2 e he
  cases ha : a e
  · simp [parity_false]
  · simp only [Bool.and_true]
    rw [show (g.vertices.map fun v => g.incident v e)=
        (g.vertices.map fun v => (g.left e==v) ^^ (g.right e==v)) by
      apply List.map_congr_left
      intro v _
      unfold Graph.incident
      cases h1 : g.left e==v <;> cases h2 : g.right e==v <;> simp_all]
    rw [parity_map_xor,parity_mark _ _ valid.1 hl,parity_mark _ _ valid.1 hr]
    rfl

/-- Summing all incident parity equations cancels every edge twice. -/
theorem total_even {g : Graph} (valid : g.Valid) (a : Nat → Bool) :
    parity (g.vertices.map fun v => parity ((g.incidence v).map a))=false := by
  rw [show (g.vertices.map fun v => parity ((g.incidence v).map a)) =
      (g.vertices.map fun v => parity (g.edges.map fun e => g.incident v e && a e)) by
    apply List.map_congr_left
    intro v _
    exact parity_filter _ _ _]
  rw [parity_swap]
  rw [show (g.edges.map fun e => parity (g.vertices.map fun v => g.incident v e && a e)) =
    (g.edges.map fun _ => false) by
      apply List.map_congr_left
      exact fun e he => edge_even valid e he a]
  exact parity_false _

theorem odd_unsat {g : Graph} (valid : g.Valid) (odd : parity (g.vertices.map g.charge)=true) :
    ¬ Satisfiable g.formula := by
  rintro ⟨a,ha⟩
  have h := (graph_formula_exact g a).mp ha
  have even := total_even valid a
  rw [show (g.vertices.map fun v => parity ((g.incidence v).map a))=g.vertices.map g.charge by
    apply List.map_congr_left
    exact h,odd] at even
  contradiction

end PvsNP.CNF.ResolutionWidth
