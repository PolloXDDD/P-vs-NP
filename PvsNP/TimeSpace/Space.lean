import PvsNP.TimeSpace.Blocks

/-!
A bounded span of visited work cells makes the live work tape finite
up to translation. At a known input position we can forget all three
absolute head coordinates. The certificate tape is blank.
-/
set_option autoImplicit false

namespace PvsNP.TimeSpace
open Locality
variable {q : Nat}

/-- The interval visited by the work head has diameter at most s.
    The initial cell counts as visited. -/
def Span (m : Machine) (x : Bits) (T s : Nat) : Prop :=
  ∀ i, i ≤ T → ∀ j, j ≤ T → ∀ c d,
    atTime m x i = .live c → atTime m x j = .live d → d.head ≤ c.head + s

def Radius (m : Machine) (x : Bits) (T s : Nat) : Prop :=
  ∀ i, i ≤ T → ∀ c, atTime m x i = .live c → -(s : Int) ≤ c.head ∧ c.head ≤ s

theorem Radius.span {m : Machine} {x : Bits} {T s : Nat} (h : Radius m x T s) :
    Span m x T (2*s) := by
  intro i hi j hj c d hc hd
  have := h i hi c hc
  have := h j hj d hd
  omega

/-- Cells outside this *relative* radius contain no stored symbols.
    A tape with erased cells may satisfy this stronger space economy
    even after travelling a long distance. -/
def Stored (s : Nat) (c : Config q) : Prop :=
  ∀ z : Int, z < -(s : Int) ∨ (s : Int) < z → c.work (c.head + z) = none

def Safe (m : Machine) (x : Bits) (t s : Nat) (c : Config m.q) : Prop :=
  ∀ i, i ≤ t → ∀ d, cut m x i c = .live d → Stored s d

abbrev Storage (m : Machine) (x : Bits) (T s : Nat) :=
  Safe m x T s { state := m.start }

theorem written_before {m : Machine} {x : Bits} {t : Nat} {c : Config m.q} {z : Int}
    (live : atTime m x t = .live c) (mark : c.work z ≠ none) :
    ∃ i, i < t ∧ ∃ d, atTime m x i = .live d ∧ d.head = z := by
  induction t generalizing c with
  | zero =>
    rw [atTime,cut] at live
    cases live
    exact False.elim (mark rfl)
  | succ t ih =>
    rw [split_time] at live
    cases e : atTime m x t with
    | halt => simp [e,jump] at live
    | live d =>
      rw [e,jump,cut] at live
      split at live
      · contradiction
      · rw [cut] at live
        cases live
        by_cases h : d.head = z
        · exact ⟨t,by omega,d,e,h⟩
        · have prev : d.work z ≠ none := by simpa [Config.advance,Ne.symm h] using mark
          obtain ⟨i,hi,d',hd,r⟩ := ih e prev
          exact ⟨i,by omega,d',hd,r⟩

theorem Span.storage {m : Machine} {x : Bits} {T s : Nat} (h : Span m x T s) :
    Storage m x T s := by
  intro i hi c hc z hz
  apply Classical.byContradiction
  intro mark
  obtain ⟨j,hj,d,hd,eq⟩ := written_before (m := m) (x := x) (t := i) hc mark
  have := h i hi j (by omega) c d hc hd
  have := h j (by omega) i hi d c hd hc
  omega

variable {m : Machine} {x : Bits} {t s : Nat} {c : Config m.q}

theorem Safe.here (h : Safe m x t s c) : Stored s c := h 0 (by omega) c rfl

def act (m : Machine) (x : Bits) (c : Config m.q) :=
  m.transition c.state (load x c.input) (load [] c.cert) (c.work c.head)

theorem Safe.next (h : Safe m x (t+1) s c) {p : Fin m.q} {b : Symbol} {i j k : Move}
    (step : act m x c = .step p b i j k) : Safe m x t s (c.advance p b i j k) := by
  intro n hn d hd
  apply h (n+1) (by omega) d
  unfold act at step
  rw [cut,step]
  exact hd

abbrev Mark (q s : Nat) := Fin q × Window s

def mark (s : Nat) (c : Config q) : Mark q s := (c.state,window s c.work c.head)

/-- At a fixed input position equal marks imply equal answers with
    any fuel, even when the two runs used different time to arrive. -/
theorem same_mark (m : Machine) (x : Bits) (t : Nat) {c d : Config m.q}
    (hc : Stored s c) (hd : Stored s d) (input : c.input = d.input)
    (eq : mark s c = mark s d) :
    m.run x [] t c = m.run x [] t d := by
  have state : c.state = d.state := congrArg Prod.fst eq
  have win : window s c.work c.head = window s d.work d.head := congrArg Prod.snd eq
  refine run_congr m x x t c d state (by intro z _ _; rw [input]) ?_
  intro z _ _
  by_cases h : z < -(s : Int) ∨ (s : Int) < z
  · rw [hc z h,hd z h]
  · exact close_of_window win z (by omega) (by omega)

end PvsNP.TimeSpace
