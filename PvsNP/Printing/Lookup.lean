import PvsNP.Printing.Format

/-!
Find the first occurrence of a unary literal index. A saved copy contains
a false terminator. At each dictionary separator that sentinel is visible
exactly for equal lengths. Shorter fields leave true, longer ones leave
blank. A match clears the unread suffix to stop at the first occurrence.
-/
set_option autoImplicit false
namespace PvsNP.Printing
open Printer

@[simp] theorem dictionary_cons (n : Nat) (ns : List Nat) :
    dictionary (n::ns) = unary n ++ false :: dictionary ns := by
  simp [dictionary,field]

theorem names_length (ns : List Nat) : ns.length ≤ (dictionary ns).length := by
  induction ns with
  | nil => simp
  | cons n ns ih => simp; omega

theorem sentinel (k n : Nat) : ((field k).drop n).head? = some false ↔ n=k := by
  rw [List.head?_drop,field]
  by_cases h : n < k
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [unary,h,Nat.ne_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [List.getElem?_singleton]
    omega

/-- o stores a unary count, o+1 the unread dictionary, o+2 the saved
    target field and o+3 the remaining part of that field. -/
def digit (o : Nat) : Code :=
  .seq (.assign (o+3) (.drop (o+3))) (.assign (o+1) (.drop (o+1)))

def miss (o : Nat) : Code :=
  .seq (.assign o (.cons true o))
    (.seq (.assign (o+3) (.copy (o+2))) (.assign (o+1) (.drop (o+1))))

def search (o : Nat) : Code :=
  .loop (o+1) (.test (o+1) (some true) (digit o)
    (.test (o+3) (some false) (.assign (o+1) .clear) (miss o)))

theorem digits (o n : Nat) (xs : Bits) (s : Mem) (h : s (o+1) = unary n ++ xs) :
    ∃ t, t (o+1) = xs ∧ t (o+3) = (s (o+3)).drop n ∧ t (o+2) = s (o+2) ∧
      Keeps (o+1) s t ∧
      ∀ v k, Runs (search o) t v k → Runs (search o) s v (4*n+k) := by
  induction n generalizing s with
  | zero =>
    have hs : s (o+1) = xs := by simpa [unary] using h
    exact ⟨s,hs,by simp,rfl,Keeps.refl _ _,fun _ _ hv => by simpa using hv⟩
  | succ n ih =>
    have hs : s (o+1) = true :: (unary n ++ xs) := by simpa [unary,List.replicate_succ] using h
    let u := set s (o+3) (s (o+3)).tail
    let w := set u (o+1) (u (o+1)).tail
    have rw' : Runs (digit o) s w 2 := Runs.seq (.assign _ _ _) (.assign _ _ _)
    have hw : w (o+1) = unary n ++ xs := by simp [w,u,hs]
    obtain ⟨t,ht,cur,save,keep,cont⟩ := ih w hw
    have ko : Keeps (o+1) s w := (Keeps.write _ (by omega : o+1 ≤ o+3)).trans
      (Keeps.write _ (Nat.le_refl _))
    refine ⟨t,ht,?_,?_,ko.trans keep,fun v k r => ?_⟩
    · simpa [w,u] using cur
    · simpa [w,u] using save
    · have tick := cont v k r
      exact (Runs.more (by simp [hs]) (.yes (by simp [hs]) rw') tick).weaken (by omega)

theorem miss_ok (o : Nat) (xs : Bits) (s : Mem) (h : s (o+1) = false::xs) :
    ∃ t, Runs (miss o) s t 3 ∧ t (o+1) = xs ∧ t (o+3) = s (o+2) ∧
      t (o+2) = s (o+2) ∧ t o = true::s o ∧ Keeps o s t := by
  let u := set s o (true::s o)
  let v := set u (o+3) (u (o+2))
  let t := set v (o+1) (v (o+1)).tail
  have k : Keeps o s u := Keeps.write _ (Nat.le_refl _)
  have l : Keeps o u v := Keeps.write _ (by omega)
  have p : Keeps o v t := Keeps.write _ (by omega)
  refine ⟨t,Runs.seq (.assign _ _ _) (.seq (.assign _ _ _) (.assign _ _ _)),
    ?_,?_,?_,?_,(k.trans l).trans p⟩ <;> simp [t,v,u,h]

theorem search_ok (o k : Nat) (ns : List Nat) (s : Mem)
    (data : s (o+1) = dictionary ns) (save : s (o+2) = field k) (cur : s (o+3) = field k) :
    ∃ t, Runs (search o) s t (6*(dictionary ns).length+1) ∧ Keeps o s t ∧
      t o = unary (ns.idxOf k) ++ s o := by
  induction ns generalizing s with
  | nil => exact ⟨s,.done data,Keeps.refl _ _,rfl⟩
  | cons n ns ih =>
    rw [dictionary_cons] at data ⊢
    obtain ⟨t,ht,tc,ts,kt,cont⟩ := digits o n (false :: dictionary ns) s data
    rw [cur] at tc
    rw [save] at ts
    have bad : (t (o+1)).head? ≠ some true := by simp [ht]
    have ne : t (o+1) ≠ [] := by simp [ht]
    by_cases eq : n=k
    · let u := set t (o+1) []
      have yes : (t (o+3)).head? = some false := by rw [tc,sentinel]; exact eq
      have end' : Runs (search o) u u 1 := .done (set_same _ _ _)
      have hit : Runs (search o) t u 5 :=
        .more ne (.no bad (.yes yes (.assign _ _ _))) end'
      refine ⟨u,(cont u 5 hit).weaken (by simp; omega),
        (kt.restrict (by omega)).trans (Keeps.write _ (by omega)),?_⟩
      simp [u,eq,kt o (by omega),unary]
    · have no : (t (o+3)).head? ≠ some false := by rw [tc]; exact mt (sentinel k n).mp eq
      obtain ⟨w,rw',dw,cw,sw,ow,kw⟩ := miss_ok o _ t ht
      obtain ⟨v,rv,kv,ev⟩ := ih w dw (sw.trans ts) (cw.trans ts)
      have step : Runs (search o) t v (3+1+1+(6*(dictionary ns).length+1)+1) :=
        .more ne (.no bad (.no no rw')) rv
      refine ⟨v,(cont v _ step).weaken (by simp; omega),
        ((kt.restrict (by omega)).trans kw).trans kv,?_⟩
      rw [ev,ow,kt o (by omega),List.idxOf_cons,ite_eq_right (by simpa using eq)]
      rw [show unary (ns.idxOf k + 1) = unary (ns.idxOf k) ++ [true] from
        (List.replicate_append_replicate (m:=1) (a:=true)).symm,List.append_assoc,List.singleton_append]

end PvsNP.Printing
