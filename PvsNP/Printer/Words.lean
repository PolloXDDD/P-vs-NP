import PvsNP.Printer.Compile

/-!
Verified source routines on words. The two-register transfer reverses a
string while prepending it. Two transfers implement ordinary concatenation.
-/
set_option autoImplicit false
namespace PvsNP.Printer

def literal (i : Nat) : Bits → Code
  | [] => .assign i .clear
  | b::bs => .seq (literal i bs) (.assign i (.cons b i))

theorem literal_ok (i : Nat) (w : Bits) (s : Mem) :
    Runs (literal i w) s (set s i w) (w.length+1) := by
  induction w with
  | nil => exact .assign _ _ _
  | cons b bs ih =>
    have e : set (set s i bs) i ((Value.cons b i).eval (set s i bs)) = set s i (b::bs) := by
      funext j
      by_cases hj : j=i <;> simp [hj,Value.eval]
    rw [← e]
    exact .seq ih (.assign _ _ _)

def transfer (src dst : Nat) : Code :=
  .loop src (.seq (.assign dst (.pushTop src dst)) (.assign src (.drop src)))

theorem transfer_ok (i j : Nat) (ne : i ≠ j) (s : Mem) :
    ∃ t, Runs (transfer i j) s t (3*(s i).length+1) ∧ t i = [] ∧
      t j = (s i).reverse ++ s j ∧ ∀ k, k≠i → k≠j → t k = s k := by
  generalize eq : s i = w
  induction w generalizing s with
  | nil => exact ⟨s,.done eq,eq,by simp,fun _ _ _ => rfl⟩
  | cons b bs ih =>
    let v := set s j (b::s j)
    let u := set v i bs
    have a : Runs (.assign j (.pushTop i j)) s v 1 := by
      simpa only [Value.eval,eq,List.head?_cons] using Runs.assign j (.pushTop i j) s
    have d : Runs (.assign i (.drop i)) v u 1 := by
      have hv : v i = b::bs := by simp [v,ne,eq]
      simpa only [Value.eval,hv,List.tail_cons] using Runs.assign i (.drop i) v
    obtain ⟨t,h,hi,hj,hk⟩ := ih u (set_same _ _ _)
    refine ⟨t,(Runs.more (by simp [eq]) (.seq a d) h).weaken (by simp; omega),hi,?_,?_⟩
    · rw [hj]
      simp [u,v,Ne.symm ne]
    · intro k ki kj
      rw [hk k ki kj]
      simp [u,v,ki,kj]

def prepend (src dst tmp : Nat) : Code :=
  .seq (.assign tmp .clear) (.seq (transfer src tmp) (transfer tmp dst))

theorem prepend_ok (i j k : Nat) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s : Mem) :
    ∃ t, Runs (prepend i j k) s t (6*(s i).length+3) ∧ t j = s i ++ s j ∧
      ∀ l, l≠i → l≠j → l≠k → t l = s l := by
  let v := set s k []
  obtain ⟨u,hu,_,uk,uo⟩ := transfer_ok i k ik v
  have e : u k = (s i).reverse := by simpa [v,ik] using uk
  obtain ⟨t,ht,_,tj,tother⟩ := transfer_ok k j (Ne.symm jk) u
  refine ⟨t,?_,?_,?_⟩
  · have a : Runs (.assign k .clear) s v 1 := .assign _ _ _
    exact (a.seq (hu.seq ht)).weaken (by simp [v,ik,e]; omega)
  · rw [tj,e,uo j (Ne.symm ij) jk]
    simp [v,jk]
  · intro l li lj lk
    rw [tother l lk lj,uo l li lk]
    exact set_other _ _ _ _ lk

/-- Drop as many bits from j as there are bits in i. -/
def skipBy (i j : Nat) : Code :=
  .loop i (.seq (.assign j (.drop j)) (.assign i (.drop i)))

theorem skip_ok (i j : Nat) (ne : i ≠ j) (s : Mem) :
    ∃ t, Runs (skipBy i j) s t (3*(s i).length+1) ∧
      t j = (s j).drop (s i).length ∧ ∀ k, k≠i → k≠j → t k = s k := by
  generalize eq : s i = w
  induction w generalizing s with
  | nil => exact ⟨s,.done eq,by simp,fun _ _ _ => rfl⟩
  | cons b bs ih =>
    let v := set s j (s j).tail
    let u := set v i bs
    have a : Runs (.assign j (.drop j)) s v 1 := .assign _ _ _
    have d : Runs (.assign i (.drop i)) v u 1 := by
      have hv : v i = b::bs := by simp [v,ne,eq]
      simpa only [Value.eval,hv,List.tail_cons] using Runs.assign i (.drop i) v
    obtain ⟨t,h,hj,hk⟩ := ih u (set_same _ _ _)
    refine ⟨t,(Runs.more (by simp [eq]) (.seq a d) h).weaken (by simp; omega),?_,?_⟩
    · rw [hj]
      simp [u,v,Ne.symm ne]
    · intro k ki kj
      rw [hk k ki kj]
      simp [u,v,ki,kj]

end PvsNP.Printer
