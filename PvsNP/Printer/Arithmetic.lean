import PvsNP.Printer.Iteration

/-!
Arithmetic on unary register values. Products are bounded nested word
concatenations. Exponentiation has fixed exponent, as in Bound.atSize.
-/
set_option autoImplicit false
namespace PvsNP.Printer
open PolyBounds
variable {X : Type} {Γ : Context X}

def count (i j : Nat) : Code :=
  .loop i (.seq (.assign j (.cons true j)) (.assign i (.drop i)))

theorem count_ok (i j : Nat) (ne : i≠j) (s : Mem) :
    ∃ t, Runs (count i j) s t (3*(s i).length+1) ∧ t j = unary (s i).length ++ s j ∧
      ∀ k, k≠i → k≠j → t k = s k := by
  generalize eq : s i = w
  induction w generalizing s with
  | nil => exact ⟨s,.done eq,rfl,fun _ _ _ => rfl⟩
  | cons b bs ih =>
    let v := set s j (true::s j)
    let u := set v i bs
    have a : Runs (.assign j (.cons true j)) s v 1 := .assign _ _ _
    have d : Runs (.assign i (.drop i)) v u 1 := by
      have hv : v i = b::bs := by simp [v,ne,eq]
      simpa only [Value.eval,hv,List.tail_cons] using Runs.assign i (.drop i) v
    obtain ⟨t,h,hj,hk⟩ := ih u (set_same _ _ _)
    refine ⟨t,(Runs.more (by simp [eq]) (.seq a d) h).weaken (by simp; omega),?_,?_⟩
    · rw [hj,show u j = true :: s j by simp [u,v,Ne.symm ne]]
      rw [List.length_cons,show unary (bs.length+1) = unary bs.length ++ [true] from
        (List.replicate_append_replicate (n:=bs.length) (m:=1) (a:=true)).symm,
        List.append_assoc,List.singleton_append]
    · intro k ki kj
      rw [hk k ki kj]
      simp [u,v,ki,kj]

theorem Build.length {w : X → Bits} (hw : Build Γ w) :
    Number Γ (fun x => (w x).length) := by
  obtain ⟨p,hp,lp,F⟩ := hw
  refine ⟨_,add (add (PolyBounds.const 1) hp) (add (mul (PolyBounds.const 3) hp) (PolyBounds.const 1)),
    fun x => ?_,fun o loc ho => ?_⟩
  · dsimp only; rw [unary_length]
    have := lp x
    omega
  obtain ⟨c,hc⟩ := F (o+1) loc (fun v => Nat.lt_succ_of_lt (ho v))
  refine ⟨.seq (.seq (.assign o .clear) c) (count (o+1) o),fun x s hs => ?_⟩
  let u := set s o []
  have init : Runs (.assign o .clear) s u 1 := .assign _ _ _
  have ku : Keeps o s u := Keeps.write _ (Nat.le_refl _)
  obtain ⟨v,cv,kv,ev⟩ := hc x u (hs.keep ho ku)
  obtain ⟨t,h,e,k⟩ := count_ok (o+1) o (by omega) v
  have := lp x
  refine ⟨t,(init.seq cv).seq (h.weaken (by rw [ev]; omega)),
    (ku.trans (kv.restrict (by omega))).trans (fun i hi => k i (by omega) (by omega)),?_⟩
  rw [e,ev,kv o (by omega),show u o = [] from set_same _ _ _,List.append_nil]

namespace Number
variable {a b : X → Nat}

theorem word (h : Number Γ a) : Build Γ (fun x => unary (a x)) := h

theorem congr (h : Number Γ a) (e : ∀ x, a x = b x) : Number Γ b := by rwa [← funext e]

theorem const (n : Nat) : Number Γ (fun _ => n) := Build.const (unary n)

theorem add (ha : Number Γ a) (hb : Number Γ b) : Number Γ (fun x => a x + b x) :=
  (ha.word.append hb.word).congr fun _ => List.replicate_append_replicate

theorem succ (ha : Number Γ a) : Number Γ (fun x => a x+1) := ha.add (const 1)

theorem sub (ha : Number Γ a) (hb : Number Γ b) : Number Γ (fun x => a x - b x) :=
  (ha.word.drop hb.word).congr fun _ => by rw [unary_length]; exact List.drop_replicate

theorem min (ha : Number Γ a) (hb : Number Γ b) : Number Γ (fun x => Min.min (a x) (b x)) :=
  (ha.sub (ha.sub hb)).congr fun _ => by omega

theorem mul (ha : Number Γ a) (hb : Number Γ b) : Number Γ (fun x => a x * b x) := by
  have h := Build.range ha (fun x _ => unary (b x)) (hb.word.up a)
  apply h.congr
  intro x
  simp only [unary,List.flatMap_def,List.map_const',List.length_finRange,
    List.flatten_replicate_replicate]

theorem pow (ha : Number Γ a) (k : Nat) : Number Γ (fun x => a x ^ k) := by
  induction k with
  | zero => exact (const 1).congr fun _ => by simp
  | succ k ih => exact (ih.mul ha).congr fun _ => (Nat.pow_succ _ _).symm

theorem bound (ha : Number Γ a) (p : Bound) : Number Γ (fun x => p.atSize (a x)) :=
  (const p.c).mul (ha.succ.pow p.k)

end Number

end PvsNP.Printer
