import PvsNP.ResolutionProof

/-! A local-to-global obstruction for ordinary numbered resolution.
The semantic support of a clause is a subcollection of constraints
which entails it. This proof concerns width, not arbitrary SAT time. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth
open VariableElimination (holds resolve override)
open ResolutionProof (Step valid step run verify)

abbrev Constraint := (Nat → Bool) → Prop

def Entails (q : Nat → Constraint) (s : List Nat) (c : Clause) : Prop :=
  ∀ a : Nat → Bool, (∀ v ∈ s, q v a) → holds a c

theorem entails_mono {q : Nat → Constraint} {s t : List Nat} {c : Clause}
    (h : Entails q s c) (sub : s ⊆ t) : Entails q t c :=
  fun a ha => h a fun v hv => ha v (sub hv)

theorem entails_resolve {q : Nat → Constraint} {s t : List Nat} {p n : Clause}
    {x : Nat} (hp : Entails q s p) (hn : Entails q t n)
    (hv : valid x p n=true) : Entails q (s++t) (resolve x p n) := by
  intro a ha
  exact ResolutionProof.resolve_sound a x p n hv
    (hp a fun v h => ha v (List.mem_append.mpr (.inl h)))
    (hn a fun v h => ha v (List.mem_append.mpr (.inr h)))

/-- A minimal support can be chosen inside any offered support.
No computational efficiency is asserted for making this choice. -/
theorem minimize {q : Nat → Constraint} {s : List Nat} {c : Clause}
    (h : Entails q s c) :
    ∃ t : List Nat, t ⊆ s ∧ t.length ≤ s.length ∧ Entails q t c ∧
      ∀ v ∈ t, ¬ Entails q (t.erase v) c := by
  classical
  by_cases minimal : ∀ v ∈ s, ¬ Entails q (s.erase v) c
  · exact ⟨s,fun _ h => h,Nat.le_refl _,h,minimal⟩
  · obtain ⟨v,hv⟩ := Classical.not_forall.mp minimal
    obtain ⟨hv,he⟩ := Classical.not_imp.mp hv
    have he := Classical.not_not.mp he
    have lt : (s.erase v).length < s.length := by
      rw [List.length_erase_of_mem hv]
      have pos : 0 < s.length := by
        cases s <;> simp_all
      omega
    obtain ⟨t,sub,len,ent,min⟩ := minimize he
    exact ⟨t,fun _ ht => List.mem_of_mem_erase (sub ht),by omega,ent,min⟩
termination_by s.length

def Critical (q : Nat → Constraint) (s : List Nat) (c : Clause) : Prop :=
  Entails q s c ∧ ∀ v ∈ s, ¬ Entails q (s.erase v) c


/-- If a vertex is repeated, deleting one occurrence leaves all
constraints available. Thus a critical support has no duplicates. -/
theorem duplicate_erase (s : List Nat) (h : ¬ s.Nodup) :
    ∃ v∈s, s ⊆ s.erase v := by
  induction s with
  | nil => simp at h
  | cons v s ih =>
    by_cases mem : v∈s
    · exact ⟨v,by simp,fun w hw => by
        rw [List.erase_cons_head]
        rcases List.mem_cons.mp hw with rfl|hw
        · exact mem
        · exact hw⟩
    · have nd : ¬ s.Nodup := fun ok => h (List.nodup_cons.mpr ⟨mem,ok⟩)
      obtain ⟨w,hw,sub⟩ := ih nd
      have ne : v≠w := fun eq => mem (eq.symm ▸ hw)
      refine ⟨w,by simp [hw],?_⟩
      rw [List.erase_cons_tail (by simpa using ne)]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp
      · exact List.mem_cons.mpr (.inr (sub hx))

theorem critical_nodup {q : Nat → Constraint} {s : List Nat} {c : Clause}
    (h : Critical q s c) : s.Nodup := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,hv,sub⟩ := duplicate_erase s bad
  exact h.2 v hv (entails_mono h.1 sub)

def Short (q : Nat → Constraint) (vertices : List Nat) (k : Nat) (c : Clause) : Prop :=
  ∃ s : List Nat, s ⊆ vertices ∧ s.length ≤ k ∧ Entails q s c

def Middle (q : Nat → Constraint) (vertices : List Nat) (k : Nat) (c : Clause) : Prop :=
  ∃ s : List Nat, s ⊆ vertices ∧ k < s.length ∧ s.length ≤ 2*k ∧ Critical q s c

/-- If an initial clause has a short support and the empty clause
does not, every successful refutation contains a critical intermediate
support above k and at most 2k. This is over actual checked steps. -/
theorem run_middle {q : Nat → Constraint} {vertices : List Nat} {k : Nat}
    {f g : Formula} {ss : List Step}
    (hs : ∀ c ∈ f, Short q vertices k c) (h : run f ss=some g)
    (hle : ¬ Short q vertices k []) (emp : [] ∈ g) :
    ∃ c ∈ g, Middle q vertices k c := by
  classical
  induction ss generalizing f with
  | nil =>
    simp [run] at h
    subst g
    exact False.elim (hle (hs [] emp))
  | cons st ss ih =>
    cases e : step f st with
    | none => simp [run,e] at h
    | some t =>
      have rest : run t ss=some g := by simpa [run,e] using h
      obtain ⟨p,n,hp,hn,hv,rfl⟩ := ResolutionProof.step_spec e
      let c := resolve st.pivot p n
      by_cases small : Short q vertices k c
      · apply ih (f:=f++[c]) (fun d hd => ?_) rest
        rcases List.mem_append.mp hd with hd|hd
        · exact hs d hd
        · simpa using (show d=c → Short q vertices k d from fun eq => eq ▸ small) (by simpa using hd)
      · obtain ⟨u,us,ul,ue⟩ := hs p (List.mem_of_getElem? hp)
        obtain ⟨v,vs,vl,ve⟩ := hs n (List.mem_of_getElem? hn)
        obtain ⟨s,sub,len,ent,min⟩ := minimize (entails_resolve ue ve hv)
        have ins : s ⊆ vertices := fun _ hx => (List.mem_append.mp (sub hx)).elim (fun h => us h) (fun h => vs h)
        have big : k<s.length := by
          apply Nat.lt_of_not_ge
          intro no
          exact small ⟨s,ins,no,ent⟩
        exact ⟨c,ResolutionProof.run_subset rest c (by simp [c]),s,ins,big,
          by rw [List.length_append] at len; omega,ent,min⟩

/-- Constraints admit a local single-bit repair at an exposed vertex. -/
def Exposed (q : Nat → Constraint) (s : List Nat) (v e : Nat) : Prop :=
  ∀ a : Nat → Bool, (∀ w ∈ s.erase v, q w a) →
    ¬ q v a → ∀ w ∈ s, q w (override a e (!a e))

/-- Every exposed bit of a minimally entailing collection is forced
to occur in the clause. Otherwise repairing that vertex preserves
the counterexample to the clause. -/
theorem exposed_mentions {q : Nat → Constraint} {s : List Nat} {c : Clause}
    {v e : Nat} (h : Critical q s c) (hv : v∈s) (repair : Exposed q s v e) :
    ∃ l∈c, l.index=e := by
  classical
  have bad := h.2 v hv
  unfold Entails at bad
  obtain ⟨a,ha⟩ := Classical.not_forall.mp bad
  obtain ⟨ha,hc⟩ := Classical.not_imp.mp ha
  have nv : ¬ q v a := by
    intro yes
    apply hc (h.1 a _)
    intro w hw
    by_cases eq : w=v
    · simpa [eq] using yes
    · exact ha w ((List.mem_erase_of_ne eq).mpr hw)
  apply Classical.byContradiction
  intro absent
  obtain ⟨l,hl,ok⟩ := h.1 _ (repair a ha nv)
  apply hc
  exact ⟨l,hl,by simpa [override,show l.index≠e from fun eq => absent ⟨l,hl,eq⟩] using ok⟩

/-- The lower bound counts distinct variable indices rather than
raw literals, so duplicated literals do not create the obstruction. -/
def width (c : Clause) : Nat := (c.map Literal.index).eraseDups.length

theorem exposed_width {q : Nat → Constraint} {s : List Nat} {c : Clause}
    (h : Critical q s c) (edges : List Nat) (nd : edges.Nodup)
    (all : ∀ e∈edges, ∃ v∈s, Exposed q s v e) :
    edges.length ≤ width c := by
  apply List.Nodup.length_le_of_subset nd
  intro e he
  obtain ⟨v,hv,rep⟩ := all e he
  obtain ⟨l,hl,eq⟩ := exposed_mentions h hv rep
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)

end PvsNP.CNF.ResolutionWidth
