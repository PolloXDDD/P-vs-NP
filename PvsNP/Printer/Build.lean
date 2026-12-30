import PvsNP.Printer.Words

/-!
Uniform word construction in a parameterized context. A builder may be
placed above any finite register prefix holding its inputs. It preserves
that prefix, tolerates arbitrary scratch values, and bounds both its cost
and output length by the same polynomial in the context size.
-/
set_option autoImplicit false
namespace PvsNP.Printer
open PolyBounds

structure Context (X : Type) where
  Var : Type
  get : Var → X → Bits
  size : X → Nat

variable {X Y : Type} {Γ : Context X} {Δ : Context Y}

def Inputs (Γ : Context X) (loc : Γ.Var → Nat) (x : X) (s : Mem) : Prop :=
  ∀ v, s (loc v) = Γ.get v x

theorem Inputs.keep {loc : Γ.Var → Nat} {x : X} {s t : Mem} {o : Nat}
    (h : Inputs Γ loc x s) (ho : ∀ v, loc v < o) (k : Keeps o s t) : Inputs Γ loc x t :=
  fun v => (k _ (ho v)).trans (h v)

def Build (Γ : Context X) (f : X → Bits) : Prop :=
  ∃ p : Nat → Nat, Poly p ∧ (∀ x, (f x).length ≤ p (Γ.size x)) ∧
    ∀ (o : Nat) (loc : Γ.Var → Nat), (∀ v, loc v < o) →
      ∃ c : Code, ∀ x s, Inputs Γ loc x s →
        ∃ t, Runs c s t (p (Γ.size x)) ∧ Keeps o s t ∧ t o = f x

def input : Context Bits := ⟨Unit,fun _ x => x,List.length⟩

namespace Build
variable {f g a : X → Bits}

theorem printable {u : Bits → Bits} (h : Build input u) : Printable u := by
  obtain ⟨p,hp,_,h⟩ := h
  obtain ⟨c,hc⟩ := h 1 (fun _ => 0) (by intro; decide)
  refine ⟨c,1,p,hp,fun x => ?_⟩
  obtain ⟨t,r,_,eq⟩ := hc x (initial x) (fun _ => set_same _ _ _)
  exact ⟨t,r,eq⟩

theorem congr (h : Build Γ f) (e : ∀ x, f x = g x) : Build Γ g := by rwa [← funext e]

theorem changeVars (h : Build Γ f) (π : Y → X) (rename : Γ.Var → Δ.Var)
    (sizes : ∀ y, Γ.size (π y) = Δ.size y)
    (vals : ∀ v y, Δ.get (rename v) y = Γ.get v (π y)) :
    Build Δ (fun y => f (π y)) := by
  obtain ⟨p,hp,hf,h⟩ := h
  refine ⟨p,hp,fun y => by rw [← sizes]; exact hf _,fun o loc ho => ?_⟩
  obtain ⟨c,hc⟩ := h o (loc ∘ rename) (fun v => ho _)
  refine ⟨c,fun y s hs => ?_⟩
  rw [← sizes]
  exact hc (π y) s (fun v => (hs (rename v)).trans (vals v y))

theorem const (w : Bits) : Build Γ (fun _ => w) := by
  refine ⟨_,PolyBounds.const (w.length+1),fun _ => by simp,fun o _ _ => ?_⟩
  exact ⟨literal o w,fun _ s _ => ⟨set s o w,literal_ok o w s,
    Keeps.write w (Nat.le_refl _),set_same _ _ _⟩⟩

theorem var (v : Γ.Var) {p : Nat → Nat} (hp : Poly p) (len : ∀ x, (Γ.get v x).length ≤ p (Γ.size x)) :
    Build Γ (Γ.get v) := by
  refine ⟨_,add hp (PolyBounds.const 1),fun x => Nat.le_trans (len x) (by simp),
    fun o loc _ => ⟨.assign o (.copy (loc v)),fun x s hs => ?_⟩⟩
  exact ⟨set s o (s (loc v)),(Runs.assign _ _ _).weaken (by omega),
    Keeps.write _ (Nat.le_refl _),(set_same _ _ _).trans (hs v)⟩

theorem raw : Build input (fun x => x) :=
  var (Γ := input) () identity (fun _ => Nat.le_refl _)

theorem append (hf : Build Γ f) (hg : Build Γ g) :
    Build Γ (fun x => f x ++ g x) := by
  obtain ⟨p,hp,lp,F⟩ := hf
  obtain ⟨q,hq,lq,G⟩ := hg
  refine ⟨_,add (add hq hp) (add (mul (PolyBounds.const 6) hp) (PolyBounds.const 3)),
    fun x => ?_,fun o loc ho => ?_⟩
  · rw [List.length_append]
    have := lp x
    have := lq x
    omega
  obtain ⟨d,hd⟩ := G o loc ho
  obtain ⟨c,hc⟩ := F (o+1) loc (fun v => Nat.lt_succ_of_lt (ho v))
  refine ⟨.seq (.seq d c) (prepend (o+1) o (o+2)), fun x s hs => ?_⟩
  obtain ⟨u,du,ku,eu⟩ := hd x s hs
  obtain ⟨v,cv,kv,ev⟩ := hc x u (hs.keep ho ku)
  obtain ⟨t,r,e,k⟩ := prepend_ok (o+1) o (o+2) (by omega) (by omega) (by omega) v
  have l := lp x
  refine ⟨t,(du.seq cv).seq (r.weaken (by rw [ev]; omega)),?_,?_⟩
  · exact (ku.trans (kv.restrict (by omega))).trans
      (fun i hi => k i (by omega) (by omega) (by omega))
  · rw [e,ev,kv o (by omega),eu]

theorem drop (hf : Build Γ f) (hg : Build Γ g) :
    Build Γ (fun x => (f x).drop (g x).length) := by
  obtain ⟨p,hp,lp,F⟩ := hf
  obtain ⟨q,hq,lq,G⟩ := hg
  refine ⟨_,add (add hp hq) (add (mul (PolyBounds.const 3) hq) (PolyBounds.const 1)),
    fun x => ?_,fun o loc ho => ?_⟩
  · rw [List.length_drop]
    have := lp x
    omega
  obtain ⟨c,hc⟩ := F o loc ho
  obtain ⟨d,hd⟩ := G (o+1) loc (fun v => Nat.lt_succ_of_lt (ho v))
  refine ⟨.seq (.seq c d) (skipBy (o+1) o),fun x s hs => ?_⟩
  obtain ⟨u,cu,ku,eu⟩ := hc x s hs
  obtain ⟨v,dv,kv,ev⟩ := hd x u (hs.keep ho ku)
  obtain ⟨t,r,e,k⟩ := skip_ok (o+1) o (by omega) v
  have l := lq x
  refine ⟨t,(cu.seq dv).seq (r.weaken (by rw [ev]; omega)),?_,?_⟩
  · exact (ku.trans (kv.restrict (by omega))).trans (fun i hi => k i (by omega) (by omega))
  · rw [e,ev,kv o (by omega),eu]

theorem choose (ha : Build Γ a) (z : Symbol) (hf : Build Γ f) (hg : Build Γ g) :
    Build Γ (fun x => if (a x).head? = z then f x else g x) := by
  obtain ⟨p,hp,_,A⟩ := ha
  obtain ⟨q,hq,lq,F⟩ := hf
  obtain ⟨r,hr,lr,G⟩ := hg
  refine ⟨_,add hp (add (add hq hr) (PolyBounds.const 1)),fun x => ?_,fun o loc ho => ?_⟩
  · have := lq x
    have := lr x
    dsimp only
    split <;> omega
  obtain ⟨a',ha'⟩ := A o loc ho
  obtain ⟨c,hc⟩ := F o loc ho
  obtain ⟨d,hd⟩ := G o loc ho
  refine ⟨.seq a' (.test o z c d),fun x s hs => ?_⟩
  obtain ⟨u,au,ku,eu⟩ := ha' x s hs
  dsimp only
  split
  · rename_i h
    obtain ⟨v,cv,kv,ev⟩ := hc x u (hs.keep ho ku)
    exact ⟨v,au.seq (.yes (by rw [eu,h]) (cv.weaken (by omega))),ku.trans kv,ev⟩
  · rename_i h
    obtain ⟨v,dv,kv,ev⟩ := hd x u (hs.keep ho ku)
    exact ⟨v,au.seq (.no (by rw [eu]; exact h) (dv.weaken (by omega))),ku.trans kv,ev⟩

end Build
end PvsNP.Printer
