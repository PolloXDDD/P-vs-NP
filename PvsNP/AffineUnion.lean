import PvsNP.AffineCutRank
import PvsNP.AffineParallel

/-! Exact union compression of forbidden affine spaces. Unlike a signed
frontier, overlapping events are combined by Boolean disjunction. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

abbrev Events := List Space
def Valid (n : Nat) (es : Events) : Prop := ∀ s∈es,s.Valid n
def hit (es : Events) (a : Bits) : Bool := es.any fun s => systemTest s.basis a

def merge (n : Nat) (s t : Space) : Option Space :=
  if subsetSpace s t then some t
  else if subsetSpace t s then some s else join n s t

theorem merge_valid {n : Nat} {s t u : Space}
    (hs : s.Valid n) (ht : t.Valid n) (h : merge n s t=some u) : u.Valid n := by
  unfold merge at h
  split at h
  · cases h; exact ht
  · split at h
    · cases h; exact hs
    · exact join_valid hs h

theorem merge_exact {n : Nat} {s t u : Space} {a : Bits}
    (hs : s.Valid n) (ht : t.Valid n) (h : merge n s t=some u)
    (len : a.length=n) :
    systemTest u.basis a=(systemTest s.basis a || systemTest t.basis a) := by
  unfold merge at h
  split at h
  next sub =>
    cases h
    have imp := subset_test hs ht sub len (a:=a)
    cases es : systemTest s.basis a <;> cases et : systemTest t.basis a <;> simp_all
  next =>
    split at h
    next sub =>
      cases h
      have imp := subset_test ht hs sub len (a:=a)
      cases es : systemTest s.basis a <;> cases et : systemTest t.basis a <;> simp_all
    next =>
      have e := join_partition hs ht h len
      cases es : systemTest s.basis a <;> cases et : systemTest t.basis a <;>
        cases eu : systemTest u.basis a <;> simp_all [indicator]

def pull (n : Nat) (s : Space) : Events → Option (Space × Events)
  | [] => none
  | t::ts => match merge n s t with
    | some u => some (u,ts)
    | none => (pull n s ts).map fun (u,rest) => (u,t::rest)

theorem pull_info {n : Nat} {s u : Space} {es rest : Events}
    (hs : s.Valid n) (he : Valid n es) (h : pull n s es=some (u,rest)) :
    u.Valid n ∧ Valid n rest ∧ rest.length+1=es.length ∧
    ∀ a : Bits,a.length=n →
      (systemTest u.basis a || hit rest a)=(systemTest s.basis a || hit es a) := by
  induction es generalizing u rest with
  | nil => contradiction
  | cons t ts ih =>
    have ht := he t (by simp)
    have htail : Valid n ts := fun x hx => he x (by simp [hx])
    unfold pull at h
    cases e : merge n s t with
    | some v =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨merge_valid hs ht e,htail,rfl,?_⟩
      intro a len
      rw [merge_exact hs ht e len]
      simp only [hit,List.any_cons,Bool.or_assoc]
    | none =>
      cases er : pull n s ts with
      | none => simp [e,er] at h
      | some z =>
        obtain ⟨v,r⟩ := z
        simp only [e,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hv,hr,hlen,hex⟩ := ih htail er
        refine ⟨hv,?_,by simp; omega,?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact hr x hx
        · intro a len
          have q := hex a len
          change (systemTest v.basis a || (systemTest t.basis a || hit r a))=
            (systemTest s.basis a || (systemTest t.basis a || hit ts a))
          rw [←Bool.or_left_comm, q, Bool.or_left_comm]

def once (n : Nat) : Events → Option Events
  | [] => none
  | s::es => match pull n s es with
    | some (u,rest) => some (u::rest)
    | none => (once n es).map (s::·)

theorem once_info {n : Nat} {es out : Events} (he : Valid n es)
    (h : once n es=some out) :
    Valid n out ∧ out.length+1=es.length ∧
    ∀ a : Bits,a.length=n → hit out a=hit es a := by
  induction es generalizing out with
  | nil => contradiction
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun x hx => he x (by simp [hx])
    unfold once at h
    cases e : pull n s es with
    | some z =>
      obtain ⟨u,rest⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      obtain ⟨hu,hr,hlen,hex⟩ := pull_info hs ht e
      refine ⟨?_,by simp; omega,hex⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu
      · exact hr x hx
    | none =>
      cases er : once n es with
      | none => simp [e,er] at h
      | some rest =>
        simp only [e,er,Option.map_some,Option.some.injEq] at h
        subst out
        obtain ⟨hr,hlen,hex⟩ := ih ht er
        refine ⟨?_,by simp; omega,?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hs
          · exact hr x hx
        · intro a len
          change (systemTest s.basis a || hit rest a)= (systemTest s.basis a || hit es a)
          rw [hex a len]

def loop (n : Nat) : Nat → Events → Events
  | 0,es => es
  | fuel+1,es => match once n es with
    | none => es
    | some out => loop n fuel out

theorem loop_info {n : Nat} (fuel : Nat) {es : Events} (he : Valid n es) :
    Valid n (loop n fuel es) ∧ (loop n fuel es).length≤es.length ∧
    (es.length≤fuel → once n (loop n fuel es)=none) ∧
    ∀ a : Bits,a.length=n → hit (loop n fuel es) a=hit es a := by
  induction fuel generalizing es with
  | zero =>
    refine ⟨he,Nat.le_refl _,?_,fun _ _ => rfl⟩
    intro h
    have e : es=[] := List.length_eq_zero_iff.mp (by omega)
    subst es; rfl
  | succ fuel ih =>
    unfold loop
    split
    next e => exact ⟨he,Nat.le_refl _,fun _ => e,fun _ _ => rfl⟩
    next out e =>
      obtain ⟨hv,hlen,hex⟩ := once_info he e
      obtain ⟨h1,h2,h3,h4⟩ := ih hv
      exact ⟨h1,by omega,fun h => h3 (by omega),fun a len => (h4 a len).trans (hex a len)⟩

def compress (n : Nat) (es : Events) : Events := loop n es.length es

theorem compress_info {n : Nat} {es : Events} (h : Valid n es) :
    Valid n (compress n es) ∧ (compress n es).length≤es.length ∧
    once n (compress n es)=none ∧
    ∀ a : Bits,a.length=n → hit (compress n es) a=hit es a := by
  obtain ⟨h1,h2,h3,h4⟩ := loop_info es.length h
  exact ⟨h1,h2,h3 (Nat.le_refl _),h4⟩

end PvsNP.CNF.Affine.Union
