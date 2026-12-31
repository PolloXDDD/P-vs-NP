import PvsNP.AffineUnion

/-! Propagate equations inferred from exact unions of forbidden cosets.
A forbidden half of the feasible base forces its complementary half. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_add total_congr)

/-- Omit equations already present in the base's canonical basis
before Gaussian reduction. No semantic entailment test is needed. -/
def relativeRows (p : Space) (rs : System) : System :=
  rs.filter fun r => !p.basis.contains r

theorem relative_bounded {n : Nat} {p : Space} {rs : System}
    (h : Bounded n rs) : Bounded n (relativeRows p rs) :=
  fun r hr => h r (List.mem_filter.mp hr).1

theorem relative_exact {p : Space} {rs : System} {a : Bits} :
    (systemTest p.basis a && systemTest (relativeRows p rs) a)=
      (systemTest p.basis a && systemTest rs a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,system_test_exact]
  constructor
  · rintro ⟨hp,hm⟩
    refine ⟨hp,?_⟩
    intro r hr
    by_cases yes : r∈p.basis
    · exact hp r yes
    · apply hm r
      apply List.mem_filter.mpr
      exact ⟨hr,by simpa using yes⟩
  · rintro ⟨hp,hm⟩
    exact ⟨hp,fun r hr => hm r (List.mem_filter.mp hr).1⟩

def restrict (n : Nat) (p : Space) (es : Events) : Events :=
  es.filterMap fun s => intersect n p (relativeRows p s.basis)

theorem restrict_valid {n : Nat} {p : Space} {es : Events}
    (hp : p.Valid n) (he : Valid n es) : Valid n (restrict n p es) := by
  intro t ht
  obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp ht
  exact intersect_valid hp (relative_bounded (he s hs).1) e

theorem restrict_exact {n : Nat} {p : Space} {es : Events} {a : Bits}
    (hp : p.Valid n) (he : Valid n es) (len : a.length=n) :
    hit (restrict n p es) a=(systemTest p.basis a && hit es a) := by
  induction es with
  | nil => simp [restrict,hit]
  | cons s es ih =>
    have q := intersect_exact hp (relative_bounded (p:=p) (he s (by simp)).1) len
    rw [relative_exact] at q
    have ht : Valid n es := fun x hx => he x (by simp [hx])
    unfold restrict
    rw [List.filterMap_cons]
    cases e : intersect n p (relativeRows p s.basis) with
    | none =>
      rw [e] at q
      change false=(systemTest p.basis a && systemTest s.basis a) at q
      change hit (restrict n p es) a=(systemTest p.basis a && (systemTest s.basis a || hit es a))
      rw [ih ht]
      cases ep : systemTest p.basis a <;> cases es' : systemTest s.basis a <;> simp [ep,es'] at q ⊢
    | some t =>
      rw [e] at q
      change systemTest t.basis a=(systemTest p.basis a && systemTest s.basis a) at q
      change (systemTest t.basis a || hit (restrict n p es) a)=
        (systemTest p.basis a && (systemTest s.basis a || hit es a))
      rw [q,ih ht,Bool.and_or_distrib_left]

def candidate (n : Nat) (p : Space) : Events → Option Space
  | [] => none
  | s::es => match difference n p s with
    | some t => some t
    | none => candidate n p es

theorem candidate_exists {n : Nat} {p t : Space} {es : Events}
    (e : candidate n p es=some t) :
    ∃ s∈es,difference n p s=some t := by
  induction es with
  | nil => contradiction
  | cons s es ih =>
    unfold candidate at e
    cases d : difference n p s with
    | some u =>
      simp only [d,Option.some.injEq] at e
      subst u
      exact ⟨s,by simp,d⟩
    | none =>
      rw [d] at e
      obtain ⟨u,hu,eq⟩ := ih e
      exact ⟨u,by simp [hu],eq⟩

theorem candidate_none {n : Nat} {p : Space} {es : Events}
    (e : candidate n p es=none) (s : Space) (hs : s∈es) :
    difference n p s=none := by
  induction es with
  | nil => contradiction
  | cons t ts ih =>
    unfold candidate at e
    cases d : difference n p t with
    | some u => simp [d] at e
    | none =>
      rw [d] at e
      rcases List.mem_cons.mp hs with rfl | hs
      · exact d
      · exact ih e hs

theorem difference_dimension {n : Nat} {p s t : Space}
    (hp : p.Valid n) (hs : s.Valid n) (e : difference n p s=some t) :
    p.key.free=t.key.free+1 := by
  have ht := difference_valid hp hs e
  have eq : total n (fun a => indicator (systemTest p.basis a))=
      total n (fun a => indicator (systemTest s.basis a)+indicator (systemTest t.basis a)) := by
    apply total_congr
    intro a len
    exact difference_partition hp hs e len
  rw [total_add,total_filter_length,total_filter_length,total_filter_length,
    ←models,←models,←models,models_length hp,models_length hs,models_length ht] at eq
  have en : (2:Nat)^p.key.free=2^s.key.free+2^t.key.free := by
    apply Int.ofNat.inj
    change (↑((2:Nat)^p.key.free) : Int)=↑((2:Nat)^s.key.free+2^t.key.free)
    rw [Int.natCast_add]
    exact eq
  obtain ⟨one,same⟩ := powers_partition en
  omega

abbrev Problem := Space × Events
def allowed (p : Problem) (a : Bits) : Bool :=
  systemTest p.1.basis a && !hit p.2 a
def result (p : Option Problem) (a : Bits) : Bool :=
  match p with
  | none => false
  | some q => allowed q a
def Problem.Valid (n : Nat) (p : Problem) : Prop := p.1.Valid n ∧ Union.Valid n p.2
def ResultValid (n : Nat) (p : Option Problem) : Prop := ∀ q,p=some q → q.Valid n

theorem cut_allowed {n : Nat} {p s t : Space} {es : Events} {a : Bits}
    (hp : p.Valid n) (he : Valid n es) (hs : s∈es)
    (e : difference n p s=some t) (len : a.length=n) :
    allowed (t,restrict n t es) a=allowed (p,es) a := by
  have ht := difference_valid hp (he s hs) e
  have ep := difference_partition hp (he s hs) e len
  have imp : systemTest s.basis a=true → hit es a=true :=
    fun h => List.any_eq_true.mpr ⟨s,hs,h⟩
  unfold allowed
  rw [restrict_exact ht he len]
  cases p1 : systemTest p.basis a <;> cases s1 : systemTest s.basis a <;>
    cases t1 : systemTest t.basis a <;> cases h1 : hit es a <;> simp_all [indicator]

theorem equal_forbidden {n : Nat} {p s : Space} {es : Events} {a : Bits}
    (hp : p.Valid n) (he : Valid n es) (hs : s∈es) (e : s.key=p.key)
    (len : a.length=n) : allowed (p,es) a=false := by
  have same := Frontier.same_test (he s hs) hp e len
  have imp : systemTest p.basis a=true → hit es a=true :=
    fun h => List.any_eq_true.mpr ⟨s,hs,same.trans h⟩
  cases ep : systemTest p.basis a <;> simp [allowed,ep,imp]

/-- Process a directly available contradiction or forced equation
before attempting the more expensive union search. -/
def ready (n : Nat) (p : Space) (es : Events) : Bool :=
  (es.any fun s => s.key==p.key) || (candidate n p es).isSome

def selected (n : Nat) (p : Space) (es : Events) : Events :=
  if ready n p es then es else compress n es

theorem selected_info {n : Nat} (p : Space) {es : Events} (he : Valid n es) :
    Valid n (selected n p es) ∧ (selected n p es).length≤es.length ∧
    (∀ a : Bits,a.length=n → hit (selected n p es) a=hit es a) := by
  unfold selected
  split
  · exact ⟨he,Nat.le_refl _,fun _ _ => rfl⟩
  · obtain ⟨h1,h2,_,h4⟩ := compress_info he
    exact ⟨h1,h2,h4⟩

theorem selected_fixed {n : Nat} {p : Space} {es : Events}
    (he : Valid n es) (no : (selected n p es).any (fun s => s.key==p.key)=false)
    (ec : candidate n p (selected n p es)=none) :
    once n (selected n p es)=none := by
  cases e : ready n p es with
  | false => simpa [selected,e] using (compress_info he).2.2.1
  | true =>
    simp only [selected,e,ite_true] at no ec
    simp [ready,no,ec] at e

/-- At most one dimension is removed per recursive step. The residual
problem is retained on fuel exhaustion, so all budgets are sound. -/
def propagate (n : Nat) : Nat → Problem → Option Problem
  | 0,p => some p
  | fuel+1,(p,es) =>
    let cs := selected n p es
    if cs.any (fun s => s.key==p.key) then none
    else match candidate n p cs with
      | none => some (p,cs)
      | some t => propagate n fuel (t,restrict n t cs)

theorem propagate_info {n : Nat} (fuel : Nat) {p : Problem}
    (hp : p.Valid n) :
    ResultValid n (propagate n fuel p) ∧
      ∀ a : Bits,a.length=n → result (propagate n fuel p) a=allowed p a := by
  induction fuel generalizing p with
  | zero =>
    exact ⟨fun q e => by cases e; exact hp,fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨p,es⟩ := p
    obtain ⟨hv,_,hex⟩ := selected_info p hp.2
    have same : ∀ a : Bits,a.length=n → allowed (p,selected n p es) a=allowed (p,es) a := by
      intro a len
      unfold allowed
      rw [hex a len]
    rw [propagate]
    split
    next e =>
      refine ⟨fun q h => by contradiction,?_⟩
      intro a len
      obtain ⟨s,hs,key⟩ := List.any_eq_true.mp e
      exact ((same a len).symm.trans (equal_forbidden hp.1 hv hs (beq_iff_eq.mp key) len)).symm
    next no =>
      cases e : candidate n p (selected n p es) with
      | none =>
        refine ⟨fun q h => by cases h; exact ⟨hp.1,hv⟩,same⟩
      | some t =>
        obtain ⟨s,hs,d⟩ := candidate_exists e
        have ht := difference_valid hp.1 (hv s hs) d
        obtain ⟨v,h⟩ := ih (p:=(t,restrict n t (selected n p es))) ⟨ht,restrict_valid ht hv⟩
        exact ⟨v,fun a len => (h a len).trans ((cut_allowed hp.1 hv hs d len).trans (same a len))⟩

def Reduced (n : Nat) (p : Problem) : Prop :=
  once n p.2=none ∧ p.2.any (fun s => s.key==p.1.key)=false ∧ candidate n p.1 p.2=none

theorem propagate_reduced {n fuel : Nat} {p q : Problem}
    (hp : p.Valid n) (budget : p.1.key.free<fuel)
    (e : propagate n fuel p=some q) : Reduced n q := by
  induction fuel generalizing p q with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨p,es⟩ := p
    obtain ⟨hv,_,_⟩ := selected_info p hp.2
    rw [propagate] at e
    split at e
    · contradiction
    next no =>
      cases ec : candidate n p (selected n p es) with
      | none =>
        rw [ec] at e
        cases e
        exact ⟨selected_fixed hp.2 (Bool.eq_false_iff.mpr no) ec,Bool.eq_false_iff.mpr no,ec⟩
      | some t =>
        rw [ec] at e
        obtain ⟨s,hs,d⟩ := candidate_exists ec
        have ht := difference_valid hp.1 (hv s hs) d
        have dim := difference_dimension hp.1 (hv s hs) d
        exact ih ⟨ht,restrict_valid ht hv⟩ (by simp_all) e

end PvsNP.CNF.Affine.Union
