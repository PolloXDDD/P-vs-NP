import PvsNP.Simulation.Chain
import PvsNP.PolyBounds

/-!
Polynomial-time maps realized by a finite family of stacks. The closure
theorem returns to the original single-work-tape definition of InP.
-/
set_option autoImplicit false
namespace PvsNP
open Simulation Simulation.Stacks

namespace Simulation.Stacks
open PolyBounds

theorem Program.in_p {Q R : Type} [Listed Q] [Listed R] (m : Program Q R)
    (time : Nat → Nat) (ht : Poly time) (L : Language)
    (h : ∀ x, ∃ b, m.eval x (time x.length) = some b ∧ (L x ↔ b=true)) :
    InP L := by
  obtain ⟨u,k,_,hu⟩ := m.realize
  obtain ⟨p,hp⟩ := mul (const k) (mul ht (add (mul (const 2) ht) (const 2)))
  refine ⟨u,p,fun x => ?_⟩
  obtain ⟨b,hb,eq⟩ := h x
  exact ⟨b,u.run_mono x [] (hp x.length) _ _ ((hu _ _ _).trans hb),eq⟩

theorem PolyMap.comp {f g : Bits → Bits} (hg : PolyMap g) (hf : PolyMap f) :
    PolyMap (g ∘ f) := by
  obtain ⟨Q,R,_,_,m,out,p,hp⟩ := hf
  obtain ⟨T,S,_,_,u,out₂,c,hc⟩ := hg
  obtain ⟨d,hd⟩ := add (ofBound p) (PolyBounds.comp (ofBound c) (ofBound p))
  refine ⟨_,_,inferInstanceAs (Listed (Chain.State Q T)),inferInstanceAs (Listed (Chain.Reg R S)),
    Chain.link m out u,Chain.dst out₂,d,fun x => ?_⟩
  obtain ⟨v,hv,pr⟩ := hp x
  obtain ⟨w,hw,pr₂⟩ := hc (f x)
  obtain ⟨s,hs,eq⟩ := Chain.finish m out u out₂ x (f x) _ _ _ v hv pr w hw pr₂
  have le := Nat.le_trans (Nat.add_le_add_left (c.mono (hp.size x)) (p.atSize x.length))
    (hd x.length)
  exact ⟨s,(Chain.link m out u).finish_mono _ le _ _ _ hs,eq⟩

/-- A nonconstant example. The input head reads only to the right. -/
def reverseProgram : Program Unit Unit where
  start := ()
  table _ a _ :=
    match a with
    | none => .inl true
    | some b => .inr ((),.right,fun _ => .cons (some b) ())

theorem reverse_finish (xs ys acc : Bits) :
    reverseProgram.finish (xs ++ ys) (ys.length+1) () xs.length (fun _ => word acc) =
      some (fun _ => word (ys.reverse ++ acc)) := by
  induction ys generalizing xs acc with
  | nil =>
    rw [Program.finish,word_load]
    simp [word,reverseProgram]
  | cons b ys ih =>
    rw [List.length_cons,Program.finish,word_load]
    have e : word (xs ++ b::ys) xs.length = some b := by
      simp [word]
    rw [e]
    have r := ih (xs ++ [b]) (b::acc)
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      Int.natCast_add,Int.natCast_one,word_cons] at r
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact r

theorem PolyMap.reverse : PolyMap List.reverse := by
  refine ⟨Unit,Unit,inferInstance,inferInstance,reverseProgram,(),⟨1,1⟩,fun x => ?_⟩
  have h := reverse_finish [] x []
  simp only [List.nil_append,List.length_nil,Int.natCast_zero,word_nil,List.append_nil] at h
  refine ⟨fun _ => word x.reverse,?_,rfl⟩
  rw [Bound.atSize,Nat.pow_one,Nat.one_mul]
  exact h

theorem PolyMap.identity : PolyMap id := by
  have e : List.reverse ∘ (List.reverse : Bits → Bits) = id := by funext x; simp
  rw [← e]
  exact PolyMap.reverse.comp PolyMap.reverse

end Simulation.Stacks

/-- The source word can be produced in polynomial time. The target
    decider may revisit any position of that word as often as its budget
    allows. Its polynomial is charged on the actual output length. -/
theorem InP.preimage {K : Language} {f : Bits → Bits} (h : InP K) (hf : PolyMap f) :
    InP (K ∘ f) := by
  obtain ⟨t,c,hc⟩ := h
  obtain ⟨Q,R,_,_,m,out,p,hp⟩ := hf
  have poly := PolyBounds.add (PolyBounds.ofBound p)
    (PolyBounds.comp (PolyBounds.ofBound c) (PolyBounds.ofBound p))
  apply (Chain.link m out (Virtual.decider t)).in_p _ poly
  intro x
  obtain ⟨b,hb,eq⟩ := hc (f x)
  obtain ⟨v,hv,pr⟩ := hp x
  refine ⟨b,Chain.run m out (Virtual.decider t) x (f x) _ _ v hv pr b ?_,eq⟩
  rw [Virtual.decider_eval]
  exact t.run_mono _ _ (c.mono (hp.size x)) _ _ hb

def Reduces (L K : Language) : Prop :=
  ∃ f : Bits → Bits, PolyMap f ∧ ∀ x, K (f x) ↔ L x

namespace Reduces

theorem refl (L : Language) : Reduces L L := ⟨id, PolyMap.identity, fun _ => Iff.rfl⟩

theorem trans {L K J : Language} (h : Reduces L K) (k : Reduces K J) : Reduces L J := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := k
  exact ⟨g ∘ f,hg.comp hf,fun x => (eg (f x)).trans (ef x)⟩

theorem in_p {L K : Language} (h : Reduces L K) (k : InP K) : InP L := by
  obtain ⟨f,hf,ef⟩ := h
  have e : K ∘ f = L := funext fun x => propext (ef x)
  exact e ▸ k.preimage hf

end Reduces

def NPComplete (K : Language) : Prop := InNP K ∧ ∀ L, InNP L → Reduces L K

theorem NPComplete.criterion {K : Language} (h : NPComplete K) : PEqualsNP ↔ InP K := by
  constructor
  · intro eq; exact (eq K).mpr h.1
  · intro k L
    exact ⟨p_subset_np,fun l => (h.2 L l).in_p k⟩

end PvsNP
