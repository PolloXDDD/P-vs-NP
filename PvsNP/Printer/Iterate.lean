import PvsNP.Printer.Tests

/-! A uniform stateful bounded loop on words. Unlike independent
range printing, each iteration receives the preceding output.
The loop keeps a real unary countdown; it allocates no new
registers or control states when the iteration count grows. -/
set_option autoImplicit false
namespace PvsNP.Printer
open PolyBounds
variable {X : Type} {Γ : Context X}

def foldDown (step : Nat → Bits → Bits) : Nat → Bits → Bits
  | 0,w => w
  | k+1,w => foldDown step k (step k w)

def iterateLoop (o : Nat) (body : Code) : Code :=
  .loop (o+1) (.seq (.assign (o+1) (.drop (o+1)))
    (.seq body (.assign o (.copy (o+2)))))

theorem iterate_loop_ok {N : Nat} (step : Nat → Bits → Bits) (o p : Nat)
    (body : Code) (need : Mem → Prop) (good : Bits → Prop)
    (stable : ∀ {s t}, need s → Keeps o s t → need t)
    (invariant : ∀ i<N,∀ w,good w → good (step i w))
    (bodySpec : ∀ i<N,∀ s : Mem,need s → good (s o) → s (o+1)=unary i →
      ∃ t,Runs body s t p ∧ Keeps (o+2) s t ∧ t (o+2)=step i (s o))
    (k : Nat) (hk : k≤N) (s : Mem) (hs : need s) (hg : good (s o))
    (hc : s (o+1)=unary k) :
    ∃ t,Runs (iterateLoop o body) s t (k*(p+3)+1) ∧ Keeps o s t ∧
      t o=foldDown step k (s o) ∧ good (t o) := by
  induction k generalizing s with
  | zero => exact ⟨s,by rw [Nat.zero_mul]; exact .done hc,Keeps.refl _ _,rfl,hg⟩
  | succ k ih =>
    let u := set s (o+1) (unary k)
    have dec : Runs (.assign (o+1) (.drop (o+1))) s u 1 := by
      have e : (Value.drop (o+1)).eval s=unary k := by simp [Value.eval,hc,unary]
      rw [show u=set s (o+1) ((Value.drop (o+1)).eval s) by rw [e]]
      exact .assign _ _ _
    have ku : Keeps o s u := Keeps.write _ (by omega)
    have uo : u o=s o := by simp [u]
    obtain ⟨v,bv,kv,ev⟩ := bodySpec k (by omega) u (stable hs ku) (uo.symm ▸ hg) (set_same _ _ _)
    let w := set v o (v (o+2))
    have copy : Runs (.assign o (.copy (o+2))) v w 1 := .assign _ _ _
    have kw : Keeps o v w := Keeps.write _ (Nat.le_refl _)
    have keep := (ku.trans (kv.restrict (by omega))).trans kw
    have wc : w (o+1)=unary k := by
      rw [show w (o+1)=v (o+1) from set_other _ _ _ _ (by omega),kv _ (by omega)]
      exact set_same _ _ _
    have wo : w o=step k (s o) := by
      change (set v o (v (o+2))) o=_
      rw [set_same,ev,uo]
    have wg : good (w o) := wo.symm ▸ invariant k (by omega) (s o) hg
    obtain ⟨t,ct,kt,et,gt⟩ := ih (by omega) w (stable hs keep) wg wc
    have ne : s (o+1)≠[] := by simp [hc,unary,List.replicate_succ]
    refine ⟨t,(Runs.more ne (dec.seq (bv.seq copy)) ct).weaken ?_,keep.trans kt,?_,gt⟩
    · rw [Nat.succ_mul]; omega
    · rw [et,wo,foldDown]

/-- The iteration domain exposes only bounded valid states and
indices to the step builder, avoiding assumptions about arbitrary
or malformed scratch registers. -/
structure IterArg (X : Type) (n : X → Nat) (good : X → Bits → Prop) where
  input : X
  index : Nat
  state : Bits
  indexLt : index<n input
  stateGood : good input state

def Context.iter (Γ : Context X) (n : X → Nat) (good : X → Bits → Prop) :
    Context (IterArg X n good) where
  Var := Γ.Var ⊕ Bool
  get
    | .inl v,z => Γ.get v z.input
    | .inr false,z => z.state
    | .inr true,z => unary z.index
  size z := Γ.size z.input

theorem fold_good (step : Nat → Bits → Bits) (N : Nat) (good : Bits → Prop)
    (h : ∀ j<N,∀ w,good w → good (step j w)) (k : Nat) (hk : k≤N)
    (w : Bits) (hg : good w) : good (foldDown step k w) := by
  induction k generalizing w with
  | zero => exact hg
  | succ k ih => exact ih (by omega) _ (h k (by omega) w hg)

theorem Build.iterate {n : X → Nat} {init : X → Bits} (hn : Number Γ n)
    (hi : Build Γ init) (good : X → Bits → Prop) (step : X → Nat → Bits → Bits)
    (p : Nat → Nat) (hp : Poly p) (size : ∀ x w,good x w → w.length≤p (Γ.size x))
    (start : ∀ x,good x (init x))
    (stable : ∀ x j, j<n x → ∀ w,good x w → good x (step x j w))
    (body : Build (Γ.iter n good) (fun z => step z.input z.index z.state)) :
    Build Γ (fun x => foldDown (step x) (n x) (init x)) := by
  obtain ⟨a,ha,la,A⟩ := hi
  obtain ⟨b,hb,lb,B⟩ := hn
  obtain ⟨d,hd,_,D⟩ := body
  simp only [unary_length] at lb
  let cost := fun s => a s+b s+b s*(d s+3)+1+p s
  have hcost : Poly cost :=
    add (add (add (add ha hb) (mul hb (add hd (PolyBounds.const 3)))) (PolyBounds.const 1)) hp
  refine ⟨cost,hcost,fun x => ?_,fun o loc ho => ?_⟩
  · have g := fold_good (step x) (n x) (good x) (stable x) (n x) (Nat.le_refl _) (init x) (start x)
    have l := size x _ g
    dsimp [cost]
    omega
  obtain ⟨ci,hci⟩ := A o loc ho
  obtain ⟨cn,hcn⟩ := B (o+1) loc (fun v => by have := ho v; omega)
  let loc' : (Γ.iter n good).Var → Nat
    | .inl v => loc v
    | .inr false => o
    | .inr true => o+1
  have ho' : ∀ v,loc' v<o+2 := by
    intro v
    cases v with
    | inl v => exact Nat.lt_trans (ho v) (by omega)
    | inr b => cases b <;> dsimp [loc'] <;> omega
  obtain ⟨cb,hcb⟩ := D (o+2) loc' ho'
  refine ⟨.seq (.seq ci cn) (iterateLoop o cb),fun x s hs => ?_⟩
  obtain ⟨u,ru,ku,eu⟩ := hci x s hs
  obtain ⟨v,rv,kv,ev⟩ := hcn x u (hs.keep ho ku)
  have keep := ku.trans (kv.restrict (by omega))
  have vo : v o=init x := (kv o (by omega)).trans eu
  have vg : good x (v o) := vo.symm ▸ start x
  have bs : ∀ j<n x,∀ m : Mem,Inputs Γ loc x m → good x (m o) →
      m (o+1)=unary j → ∃ t,Runs cb m t (d (Γ.size x)) ∧
        Keeps (o+2) m t ∧ t (o+2)=step x j (m o) := by
    intro j hj m hm hg hc
    apply hcb ⟨x,j,m o,hj,hg⟩ m
    intro z
    cases z with
    | inl q => exact hm q
    | inr b => cases b <;> first | rfl | exact hc
  obtain ⟨t,r,kt,out,_⟩ := iterate_loop_ok (step x) o (d (Γ.size x)) cb
    (Inputs Γ loc x) (good x) (fun h k => h.keep ho k) (stable x) bs
    (n x) (Nat.le_refl _) v (hs.keep ho keep) vg ev
  refine ⟨t,((ru.seq rv).seq r).weaken ?_,keep.trans kt,?_⟩
  · dsimp [cost]
    have l := Nat.mul_le_mul_right (d (Γ.size x)+3) (lb x)
    omega
  · rw [out,vo]

end PvsNP.Printer
