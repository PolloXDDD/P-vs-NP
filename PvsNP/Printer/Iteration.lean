import PvsNP.Printer.Build

/-!
A uniform finite-range printer. A single body accepts a unary index
register, including when the bound varies with the input. Counting down
and prepending yields the order of List.finRange exactly.
-/
set_option autoImplicit false
namespace PvsNP.Printer
open PolyBounds
variable {X : Type} {Γ : Context X} {n : X → Nat}

def unary (n : Nat) : Bits := List.replicate n true

@[simp] theorem unary_length (n : Nat) : (unary n).length = n := List.length_replicate

def Number (Γ : Context X) (n : X → Nat) := Build Γ (fun x => unary (n x))

abbrev Indices (n : X → Nat) := (x : X) × Fin (n x)

def Context.extend (Γ : Context X) (n : X → Nat) : Context (Indices n) where
  Var := Option Γ.Var
  get
    | none, y => unary y.2.val
    | some v, y => Γ.get v y.1
  size y := Γ.size y.1

theorem Build.up {f : X → Bits} (h : Build Γ f) (n : X → Nat) :
    Build (Γ.extend n) (fun y => f y.1) :=
  h.changeVars Sigma.fst some (fun _ => rfl) (fun _ _ => rfl)

theorem Number.up {f : X → Nat} (h : Number Γ f) (n : X → Nat) :
    Number (Γ.extend n) (fun y => f y.1) := Build.up h n

theorem Number.index (h : Number Γ n) :
    Number (Γ.extend n) (fun y => y.2.val) := by
  obtain ⟨p,hp,hb,_⟩ := h
  apply Build.var (Γ := Γ.extend n) none hp
  intro y
  have b := hb y.1
  simp only [unary_length] at b
  change (unary y.2.val).length ≤ p (Γ.size y.1)
  rw [unary_length]
  exact Nat.le_trans (Nat.le_of_lt y.2.isLt) b

def forRange (o : Nat) (body : Code) : Code :=
  .loop (o+1) (.seq (.assign (o+1) (.drop (o+1)))
    (.seq body (prepend (o+2) o (o+3))))

theorem take_step {n : Nat} (f : Fin n → Bits) (k : Nat) (h : k < n) :
    ((List.finRange n).take (k+1)).flatMap f =
      ((List.finRange n).take k).flatMap f ++ f ⟨k,h⟩ := by
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.flatMap_append]
  simp

theorem forRange_ok {N : Nat} (f : Fin N → Bits) (o p : Nat) (body : Code)
    (small : ∀ i, (f i).length ≤ p) (need : Mem → Prop)
    (stable : ∀ {s t}, need s → Keeps o s t → need t)
    (step : ∀ (i : Fin N) (s : Mem), need s → s (o+1) = unary i.val →
      ∃ t, Runs body s t p ∧ Keeps (o+2) s t ∧ t (o+2) = f i)
    (k : Nat) (hk : k ≤ N) (s : Mem) (hs : need s) (counter : s (o+1) = unary k) :
    ∃ t, Runs (forRange o body) s t (k*(7*p+5)+1) ∧ Keeps o s t ∧
      t o = ((List.finRange N).take k).flatMap f ++ s o := by
  induction k generalizing s with
  | zero => exact ⟨s,by rw [Nat.zero_mul]; exact .done counter,Keeps.refl _ _,by simp⟩
  | succ k ih =>
    let i : Fin N := ⟨k,hk⟩
    let u := set s (o+1) (unary k)
    have dec : Runs (.assign (o+1) (.drop (o+1))) s u 1 := by
      have e : (Value.drop (o+1)).eval s = unary k := by
        simp [Value.eval,counter,unary]
      rw [show u = set s (o+1) ((Value.drop (o+1)).eval s) by rw [e]]
      exact .assign _ _ _
    have ku : Keeps o s u := Keeps.write _ (by omega)
    obtain ⟨v,bv,kv,ev⟩ := step i u (stable hs ku) (set_same _ _ _)
    obtain ⟨w,cw,ew,kw⟩ := prepend_ok (o+2) o (o+3) (by omega) (by omega) (by omega) v
    have keep : Keeps o s w := (ku.trans (kv.restrict (by omega))).trans
      (fun j hj => kw j (by omega) (by omega) (by omega))
    have ww : w (o+1) = unary k := by
      rw [kw _ (by omega) (by omega) (by omega),kv _ (by omega)]
      exact set_same _ _ _
    obtain ⟨t,ct,kt,et⟩ := ih (by omega) w (stable hs keep) ww
    have ne : s (o+1) ≠ [] := by simp [counter,unary,List.replicate_succ]
    refine ⟨t,(Runs.more ne (dec.seq (bv.seq cw)) ct).weaken ?_,keep.trans kt,?_⟩
    · have := small i
      rw [Nat.succ_mul k (7*p+5),ev]
      omega
    · rw [et,ew,ev,kv o (by omega),take_step f k hk,List.append_assoc]
      rw [show u o = s o by simp [u]]

theorem Build.range (hn : Number Γ n) (f : (x : X) → Fin (n x) → Bits)
    (hf : Build (Γ.extend n) (fun y => f y.1 y.2)) :
    Build Γ (fun x => (List.finRange (n x)).flatMap (f x)) := by
  obtain ⟨p,hp,lp,C⟩ := hn
  obtain ⟨q,hq,lq,F⟩ := hf
  simp only [unary_length] at lp
  refine ⟨_,add (add (PolyBounds.const 1) hp)
    (add (mul hp (add (mul (PolyBounds.const 7) hq) (PolyBounds.const 5))) (PolyBounds.const 1)),
    fun x => ?_,fun o loc ho => ?_⟩
  · have h := StepCNF.flatMap_length_le (List.finRange (n x)) (f x) (q (Γ.size x))
      (fun i _ => lq ⟨x,i⟩)
    rw [List.length_finRange] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul (lp x)
      (show q (Γ.size x) ≤ 7*q (Γ.size x)+5 by omega)) (by omega))
  obtain ⟨counter,hc⟩ := C (o+1) loc (fun v => Nat.lt_succ_of_lt (ho v))
  let loc' : (Γ.extend n).Var → Nat := fun v => Option.elim v (o+1) loc
  have ho' (v : (Γ.extend n).Var) : loc' v < o+2 := by
    cases v with
    | none => exact Nat.lt_succ_self _
    | some v => exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (ho v))
  obtain ⟨body,hb⟩ := F (o+2) loc' ho'
  refine ⟨.seq (.seq (.assign o .clear) counter) (forRange o body),fun x s hs => ?_⟩
  let u := set s o []
  have init : Runs (.assign o .clear) s u 1 := .assign _ _ _
  have ku : Keeps o s u := Keeps.write _ (Nat.le_refl _)
  obtain ⟨v,cv,kv,ev⟩ := hc x u (hs.keep ho ku)
  have step (i : Fin (n x)) (w : Mem) (hw : Inputs Γ loc x w) (e : w (o+1) = unary i.val) :
      ∃ t, Runs body w t (q (Γ.size x)) ∧ Keeps (o+2) w t ∧ t (o+2) = f x i := by
    apply hb ⟨x,i⟩
    rintro (_ | j)
    · exact e
    · exact hw j
  have keep := ku.trans (kv.restrict (by omega))
  obtain ⟨t,r,k,e⟩ := forRange_ok (f x) o (q (Γ.size x)) body (fun i => lq ⟨x,i⟩)
    (Inputs Γ loc x) (fun h k => h.keep ho k) step (n x) (Nat.le_refl _) v (hs.keep ho keep) ev
  refine ⟨t,(init.seq cv).seq (r.weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ (lp x)) 1)),
    keep.trans k,?_⟩
  rw [e,kv o (by omega),show u o = [] from set_same _ _ _]
  rw [List.take_of_length_le (by simp),List.append_nil]

end PvsNP.Printer
