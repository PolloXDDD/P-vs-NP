import PvsNP.BooleanPCPeeling

/-! Finite relevant supports of clause-position sets, following
the expansion-support construction in Filmus, "Another look at
degree lower bounds for polynomial calculus", Section 4 (2019).
No expander existence or dynamic degree lower bound is assumed. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure

def clauseAt (f : Formula) (i : Nat) : Clause := f[i]?.getD []
def Occurs (f : Formula) (j x : Nat) : Prop := ∃ l∈clauseAt f j,l.index=x

def BoundaryVar (f : Formula) (s : List Nat) (x : Nat) : Prop :=
  ∃ j∈s,Occurs f j x ∧ ∀ k∈s,Occurs f k x → k=j

noncomputable def boundaryList (n : Nat) (f : Formula) (s : List Nat) : List Nat := by
  classical
  exact (List.range n).filter fun x => decide (BoundaryVar f s x)

theorem mem_boundary {n : Nat} {f : Formula} {s : List Nat} {x : Nat} :
    x∈boundaryList n f s ↔ x<n ∧ BoundaryVar f s x := by
  classical
  simp [boundaryList]

theorem boundary_nodup (n : Nat) (f : Formula) (s : List Nat) :
    (boundaryList n f s).Nodup := by
  classical
  exact List.Pairwise.filter _ List.nodup_range

def join (s t : List Nat) : List Nat := (s++t).eraseDups

theorem mem_join {s t : List Nat} {i : Nat} : i∈join s t ↔ i∈s ∨ i∈t := by
  simp [join,List.mem_eraseDups,List.mem_append]

theorem join_nodup (s t : List Nat) : (join s t).Nodup :=
  PvsNP.CutRank.nodup_unique (s++t)

theorem join_length (s t : List Nat) : (join s t).length≤s.length+t.length := by
  have h := (join_nodup s t).length_le_of_subset (l₂ := s++t)
    (fun _ hx => List.mem_append.mpr (mem_join.mp hx))
  simpa using h

theorem boundary_join {f : Formula} {s t : List Nat} {x : Nat}
    (h : BoundaryVar f (join s t) x) : BoundaryVar f s x ∨ BoundaryVar f t x := by
  obtain ⟨j,hj,occ,unique⟩ := h
  rcases mem_join.mp hj with hs|ht
  · exact Or.inl ⟨j,hs,occ,fun k hk ok => unique k (mem_join.mpr (Or.inl hk)) ok⟩
  · exact Or.inr ⟨j,ht,occ,fun k hk ok => unique k (mem_join.mpr (Or.inr hk)) ok⟩

def SmallSet (f : Formula) (r : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ (∀ j∈s,j<f.length) ∧ s.length≤r

/-- Integer ratio a/b for expansion, avoiding any real arithmetic. -/
def BoundaryExpansion (n : Nat) (f : Formula) (r a b : Nat) : Prop :=
  ∀ s : List Nat,SmallSet f r s → a*s.length≤b*(boundaryList n f s).length

def Relevant (f : Formula) (r : Nat) (v s : List Nat) : Prop :=
  SmallSet f r s ∧ ∀ x,BoundaryVar f s x → x∈v

theorem relevant_empty (f : Formula) (r : Nat) (v : List Nat) : Relevant f r v [] := by
  refine ⟨⟨by simp,by simp,by simp⟩,?_⟩
  intro x h
  obtain ⟨j,hj,_⟩ := h
  contradiction

theorem relevant_half {n r a b D : Nat} {f : Formula} {v s : List Nat}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a)
    (budget : 2*b*D≤a*r) (vl : v.length≤D) (rel : Relevant f r v s) :
    2*s.length≤r := by
  have bound := ex s rel.1
  have subset : (boundaryList n f s)⊆v := fun _ hx => rel.2 _ (mem_boundary.mp hx).2
  have bl := (boundary_nodup n f s).length_le_of_subset subset
  have h : a*s.length≤b*D := Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.le_trans bl vl))
  have h2 := Nat.mul_le_mul_left 2 h
  have h2' : a*(2*s.length)≤a*r := by
    calc
      a*(2*s.length)=2*(a*s.length) := by ac_rfl
      _≤2*(b*D) := h2
      _=2*b*D := by rw [Nat.mul_assoc]
      _≤a*r := budget
  by_cases le : 2*s.length≤r
  · exact le
  · have lt : r<2*s.length := by omega
    have bad := Nat.mul_lt_mul_of_pos_left lt apos
    omega

theorem relevant_join {n r a b D : Nat} {f : Formula} {v s t : List Nat}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (vl : v.length≤D) (hs : Relevant f r v s) (ht : Relevant f r v t) :
    Relevant f r v (join s t) := by
  have sl := relevant_half ex apos budget vl hs
  have tl := relevant_half ex apos budget vl ht
  refine ⟨⟨join_nodup _ _,?_,?_⟩,?_⟩
  · intro i hi
    exact (mem_join.mp hi).elim (hs.1.2.1 i) (ht.1.2.1 i)
  · have len := join_length s t
    omega
  · intro x hx
    exact (boundary_join hx).elim (hs.2 x) (ht.2 x)

/-- The union of all relevant sets can be obtained by covering the
finite universe of clause positions. Existence is proved without
claiming efficient enumeration. -/
theorem relevant_cover {n r a b D : Nat} {f : Formula} {v : List Nat}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (vl : v.length≤D) (xs : List Nat) {s : List Nat} (rel : Relevant f r v s) :
    ∃ t,Relevant f r v t ∧ s⊆t ∧
      ∀ i∈xs,(∃ u,Relevant f r v u ∧ i∈u)→i∈t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rel,fun _ h => h,by simp⟩
  | cons i xs ih =>
    by_cases existsK : ∃ u,Relevant f r v u ∧ i∈u
    · obtain ⟨u,ur,ui⟩ := existsK
      have j := relevant_join ex apos budget vl rel ur
      obtain ⟨t,tr,inc,all⟩ := ih j
      refine ⟨t,tr,fun k hk => inc (mem_join.mpr (Or.inl hk)),?_⟩
      intro k hk he
      rcases List.mem_cons.mp hk with rfl|hk
      · exact inc (mem_join.mpr (Or.inr ui))
      · exact all k hk he
    · obtain ⟨t,tr,inc,all⟩ := ih rel
      refine ⟨t,tr,inc,?_⟩
      intro k hk he
      rcases List.mem_cons.mp hk with rfl|hk
      · exact False.elim (existsK he)
      · exact all k hk he

def MaximalSupport (f : Formula) (r : Nat) (v s : List Nat) : Prop :=
  Relevant f r v s ∧ ∀ t,Relevant f r v t → t⊆s

theorem support_exists {n r a b D : Nat} {f : Formula} {v : List Nat}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (vl : v.length≤D) : ∃ s,MaximalSupport f r v s := by
  obtain ⟨s,rel,_,cover⟩ := relevant_cover ex apos budget vl (List.range f.length)
    (relevant_empty f r v)
  refine ⟨s,rel,?_⟩
  intro t tr i hi
  exact cover i (List.mem_range.mpr (tr.1.2.1 i hi)) ⟨t,tr,hi⟩

theorem support_same_set {f : Formula} {r : Nat} {v s t : List Nat}
    (hs : MaximalSupport f r v s) (ht : MaximalSupport f r v t) :
    s⊆t ∧ t⊆s := ⟨ht.2 s hs.1,hs.2 t ht.1⟩

theorem support_monotone {f : Formula} {r : Nat} {v w s t : List Nat}
    (hs : MaximalSupport f r v s) (ht : MaximalSupport f r w t) (inc : v⊆w) :
    s⊆t := ht.2 s ⟨hs.1.1,fun x hx => inc (hs.1.2 x hx)⟩

def InObjects (f : Formula) (s : List Nat) (x : Nat) : Prop :=
  ∃ j∈s,Occurs f j x

/-- Extension by variables which already occur in the larger
support does not enlarge that support (the support-locality step). -/
theorem support_locality {n r a b D : Nat} {f : Formula} {v w s t : List Nat}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (vl : v.length≤D) (wl : w.length≤D)
    (hs : MaximalSupport f r v s) (ht : MaximalSupport f r w t)
    (inc : ∀ x∈v,x∈w ∨ InObjects f t x) :
    s⊆t := by
  have sl := relevant_half ex apos budget vl hs.1
  have tl := relevant_half ex apos budget wl ht.1
  have j : Relevant f r w (join s t) := by
    refine ⟨⟨join_nodup _ _,?_,?_⟩,?_⟩
    · intro i hi
      exact (mem_join.mp hi).elim (hs.1.1.2.1 i) (ht.1.1.2.1 i)
    · have len := join_length s t
      omega
    · intro x hx
      obtain ⟨i,hi,occ,un⟩ := hx
      by_cases it : i∈t
      · exact ht.1.2 x ⟨i,it,occ,fun j hj o => un j (mem_join.mpr (Or.inr hj)) o⟩
      · have si : i∈s := (mem_join.mp hi).resolve_right it
        have vmem := hs.1.2 x ⟨i,si,occ,fun j hj o => un j (mem_join.mpr (Or.inl hj)) o⟩
        rcases inc x vmem with wmem|obj
        · exact wmem
        · obtain ⟨j,jt,jo⟩ := obj
          have eq := un j (mem_join.mpr (Or.inr jt)) jo
          exact False.elim (it (eq ▸ jt))
  exact fun i hi => ht.2 _ j (mem_join.mpr (Or.inl hi))

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
