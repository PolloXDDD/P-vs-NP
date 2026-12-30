import PvsNP.Contexts.States

/-!
One, two or three zero bits suffice to reach a literal boundary
when a piece starts in a return, an index, or a sign. Failed
returns and pieces ending before that point are covered too.
-/
set_option autoImplicit false
namespace PvsNP.Contexts
open CNF

def run (n : Nat) (x : Bits) := List.replicate n true ++ false :: x

def Aligned : Nat → Bits → Bits → Prop
  | 0, x, y => Boundary x y
  | d+1, x, y => x = y ∨ ∃ n a b, x = run n a ∧ y = run n b ∧ Aligned d a b

def Chain (d : Nat) (x y : Bits) : Prop := ∀ e, e ≤ d → Aligned e x y

def Across (x y : Bits) : Prop :=
  ∀ (w z : Bits) (p : Phase) (i : Int), Valid w p i →
    scan w p i (x ++ z) = scan w p i (y ++ z)

theorem back_run {x y : Bits} (e : Boundary x y) (n : Nat) (w z : Bits)
    (sat : Bool) (i : Int) (h : Valid w (.back sat) i) :
    scan w (.back sat) i (run n x ++ z) = scan w (.back sat) i (run n y ++ z) := by
  induction n generalizing i with
  | zero =>
    cases val : load w i with
    | none =>
      have pos := blank_left h val
      have b := e w z (afterLiteral sat) (.inr h.2.2)
      have zero : Move.right.apply i = 0 := by simp [Move.apply,pos]
      simpa only [run,List.replicate_zero,List.nil_append,List.cons_append,scan,command,
        Bool.false_eq_true,ite_false,val,Option.isNone_none,ite_true,zero] using b
    | some v => simp [run,scan,command,val]
  | succ n ih =>
    cases val : load w i with
    | none => simp [run,List.replicate_succ,scan,command,val]
    | some v =>
      have step : command (.back sat) true (load w i) = some (.back sat,.left) := by
        simp [command,val]
      have a := ih _ (advance h step)
      change scan w (.back sat) i (true :: (run n x ++ z)) =
        scan w (.back sat) i (true :: (run n y ++ z))
      rw [scan,scan,step]
      exact a

theorem from_back {x y : Bits} (e : Aligned 1 x y) (w z : Bits)
    (sat : Bool) (i : Int) (h : Valid w (.back sat) i) :
    scan w (.back sat) i (x ++ z) = scan w (.back sat) i (y ++ z) := by
  rcases e with rfl | ⟨n,a,b,rfl,rfl,bound⟩
  · rfl
  · exact back_run bound n w z sat i h

theorem from_index {x y : Bits} (e : Aligned 2 x y) (w z : Bits)
    (sat sign : Bool) (i : Int) (h : Valid w (.index sat sign) i) :
    scan w (.index sat sign) i (x ++ z) = scan w (.index sat sign) i (y ++ z) := by
  rcases e with rfl | ⟨n,a,b,rfl,rfl,tail⟩
  · rfl
  · rw [run,run,List.append_assoc,List.append_assoc,List.cons_append,List.cons_append,
      scan_index,scan_index,scan,scan]
    cases val : load w (i+n) with
    | none => rfl
    | some v =>
      have step : command (.index sat sign) false (load w (i+n)) =
          some (.back (sat || (v == sign)),.left) := by simp [command,val]
      have pos : Valid w (.index sat sign) (i+n) := by
        change 0 ≤ i at h
        change 0 ≤ i+n
        omega
      exact from_back tail w z _ _ (advance pos step)

theorem chain_across {x y : Bits} (e : Chain 3 x y) : Across x y := by
  intro w z p i valid
  cases p with
  | boundary s =>
    obtain ⟨rfl,ok⟩ := valid
    exact (show Boundary x y from e 0 (by decide)) w z s ok
  | back sat => exact from_back (e 1 (by decide)) w z sat i valid
  | index sat sign => exact from_index (e 2 (by decide)) w z sat sign i valid
  | sign sat =>
    change i = 0 at valid
    subst i
    rcases e 3 (by decide) with rfl | ⟨n,a,b,rfl,rfl,tail⟩
    · rfl
    · cases n with
      | zero => exact from_index tail w z sat false 0 (Int.le_refl _)
      | succ n =>
        have shift : Aligned 2 (run n a) (run n b) := by
          rcases e 2 (by decide) with eq | ⟨m,u,v,ea,eb,t⟩
          · have h : a = b := (List.cons.inj (List.append_cancel_left eq)).2
            exact .inl (by rw [h])
          · have part {r s : Nat} {u v : Bits} (eq : run r u = run s v) : r = s ∧ u = v := by
              apply Cumulative.header_prefix
              simpa [Cumulative.header,run] using eq
            obtain ⟨rfl,rfl⟩ := part ea
            obtain ⟨_,rfl⟩ := part eb
            exact .inr ⟨n,a,b,rfl,rfl,t⟩
        rw [run,run,List.replicate_succ,List.cons_append,List.cons_append,List.cons_append,
          List.cons_append]
        exact from_index shift w z sat true 0 (Int.le_refl _)

/-- Arbitrary two-sided contexts, without any syntax promise. -/
def Equivalent (x y : Bits) : Prop :=
  ∀ u z, LanguageOfCNF (u ++ x ++ z) ↔ LanguageOfCNF (u ++ y ++ z)

theorem Across.scan_eq {x y : Bits} (e : Across x y) (u w z : Bits) (p : Phase)
    (i : Int) (h : Valid w p i) :
    scan w p i (u ++ x ++ z) = scan w p i (u ++ y ++ z) := by
  induction u generalizing p i with
  | nil => exact e w z p i h
  | cons a u ih =>
    simp only [List.cons_append,scan]
    cases step : command p a (load w i) with
    | none => rfl
    | some pair =>
      obtain ⟨p',d⟩ := pair
      exact ih _ _ (advance h step)

theorem Across.equivalent {x y : Bits} (e : Across x y) : Equivalent x y := by
  intro u z
  rw [CutCapacity.language_scan,CutCapacity.language_scan]
  exact exists_congr fun w => by rw [e.scan_eq u w z (.boundary .fresh) 0 ⟨rfl,.inl rfl⟩]

end PvsNP.Contexts
