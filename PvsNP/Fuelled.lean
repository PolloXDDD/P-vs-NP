import PvsNP.Lookup.Verifier
import PvsNP.Stabilization

/-!
A concrete cost-preserving transport in the original three-tape model.
The certificate tape supplies a clock, with one source transition per bit.
Blank-source and forward-certificate variants share the same machine table
construction. Neither variant assumes global termination of the source.
-/
set_option autoImplicit false
namespace PvsNP.Fuelled
open Lookup (Reads reads_load)

/-- Reject on exhaustion. In blank mode, the source sees a blank certificate
    and the certificate contains only fuel. In data mode, it sees the bits,
    but the simulated certificate head must move right on every step. -/
abbrev clocked (m : Machine) (data : Bool) : Machine :=
  { m with transition := fun s a w d =>
      match w with
      | none => .halt false
      | some b =>
        match m.transition s a (if data then some b else none) d with
        | .halt ans => .halt ans
        | .step u v i _ k => .step u v i .right k }

abbrev clockAt {q : Nat} (c : Config q) (i : Int) : Config q :=
  { c with cert := i }

/-- Exact simulation of a blank-certificate source, regardless of the
    source's input-head, certificate-head, and work-head movements. -/
theorem blank_run (m : Machine) (x w ws : Bits) (c : Config m.q)
    (i : Int) (extra : Nat) (rd : Reads (load w) i ws) :
    (clocked m false).run x w (ws.length+1+extra) (clockAt c i) =
      some ((m.run x [] ws.length c).getD false) := by
  induction ws generalizing c i with
  | nil =>
    have blank : load w i = none := rd.head
    rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
      Machine.run.eq_2 (clocked m false)]
    simp [blank, Machine.run]
  | cons a ws ih =>
    have bit : load w i = some a := rd.head
    have rest : Reads (load w) (i+1) ws := rd.tail
    have blank : load [] c.cert = none := by simp [load]
    rw [show (a::ws).length+1+extra = (ws.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (clocked m false),show (a::ws).length = ws.length+1 from rfl,
      Machine.run.eq_2 m,blank]
    simp only [clocked,clockAt,bit,Bool.false_eq_true,ite_false]
    cases step : m.transition c.state (load x c.input) none (c.work c.head) with
    | halt b => rfl
    | step u v di dj dk =>
      change (clocked m false).run x w (ws.length+1+extra)
        (clockAt (c.advance u v di dj dk) (i+1)) = _
      exact ih _ _ rest

theorem blank_eval (m : Machine) (x w : Bits) :
    (clocked m false).eval x w (w.length+1) =
      some ((m.eval x [] w.length).getD false) := by
  exact blank_run m x w w {state:=m.start} 0 0 (reads_load w)

theorem blank_total (m : Machine) : Total (clocked m false) linear := by
  intro x w
  rw [linear_at]
  exact ⟨_,(clocked m false).run_mono x w (n:=w.length+1) (by omega) _ _ (blank_eval m x w)⟩

/-- A bounded source may be incomplete or nonhalting beyond the budget. -/
def BoundedAccepts (m : Machine) (b : Bound) : Language :=
  fun x => m.eval x [] (b.atSize x.length) = some true

theorem getD_true (o : Option Bool) : o.getD false = true ↔ o = some true := by
  cases o with
  | none => simp
  | some a => cases a <;> simp

theorem blank_verifies (m : Machine) (b : Bound) :
    Verifies (clocked m false) linear b (BoundedAccepts m b) := by
  refine ⟨blank_total m,fun x => ?_⟩
  have clock (w : Bits) : (clocked m false).eval x w (linear.atSize (x.length+w.length)) =
      some ((m.eval x [] w.length).getD false) := by
    rw [linear_at]
    exact (clocked m false).run_mono x w (n:=w.length+1) (by omega) _ _ (blank_eval m x w)
  constructor
  · intro accepts
    let w := List.replicate (b.atSize x.length) false
    refine ⟨w,by simp [w],?_⟩
    rw [clock,show w.length = b.atSize x.length by simp [w]]
    simp [BoundedAccepts] at accepts
    simp [accepts]
  · rintro ⟨w,len,yes⟩
    rw [clock] at yes
    have src := (getD_true _).mp (Option.some.inj yes)
    exact m.run_mono x [] len _ _ src

theorem bounded_acceptance_in_np (m : Machine) (b : Bound) :
    InNP (BoundedAccepts m b) := ⟨b,clocked m false,linear,blank_verifies m b⟩

/-- A source step always advances its certificate head. Other head
    movements and work-tape writes remain entirely unrestricted. -/
def ForwardCert (m : Machine) : Prop :=
  ∀ s a w d u v i j k,
    m.transition s a w d = .step u v i j k → j = .right

/-- In data mode, each available bit is both a certificate symbol and
    one unit of fuel. Exhaustion takes precedence over a blank-source step. -/
theorem data_run (m : Machine) (forward : ForwardCert m) (x w ws : Bits)
    (c : Config m.q) (extra : Nat) (rd : Reads (load w) c.cert ws) :
    (clocked m true).run x w (ws.length+1+extra) c =
      some ((m.run x w ws.length c).getD false) := by
  induction ws generalizing c with
  | nil =>
    have blank : load w c.cert = none := rd.head
    rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
      Machine.run.eq_2 (clocked m true)]
    simp [blank, Machine.run]
  | cons a ws ih =>
    have bit : load w c.cert = some a := rd.head
    have rest : Reads (load w) (c.cert+1) ws := rd.tail
    rw [show (a::ws).length+1+extra = (ws.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (clocked m true),show (a::ws).length = ws.length+1 from rfl,
      Machine.run.eq_2 m,bit]
    simp only [clocked,ite_true]
    cases step : m.transition c.state (load x c.input) (some a) (c.work c.head) with
    | halt b => rfl
    | step u v di dj dk =>
      have right := forward _ _ _ _ _ _ _ _ _ step
      subst dj
      exact ih _ rest

theorem data_eval (m : Machine) (forward : ForwardCert m) (x w : Bits) :
    (clocked m true).eval x w (w.length+1) =
      some ((m.eval x w w.length).getD false) :=
  data_run m forward x w w {state:=m.start} 0 (reads_load w)

theorem data_total (m : Machine) (forward : ForwardCert m) :
    Total (clocked m true) linear := by
  intro x w
  rw [linear_at]
  exact ⟨_,(clocked m true).run_mono x w (n:=w.length+1) (by omega) _ _ (data_eval m forward x w)⟩

/-- Only accepting executions completed within certificate length count.
    No promise is made about source behavior after that length. -/
def ForwardLanguage (m : Machine) (b : Bound) : Language :=
  fun x => ∃ w : Bits, w.length ≤ b.atSize x.length ∧ m.eval x w w.length = some true

theorem data_verifies (m : Machine) (forward : ForwardCert m) (b : Bound) :
    Verifies (clocked m true) linear b (ForwardLanguage m b) := by
  refine ⟨data_total m forward,fun x => ?_⟩
  have clock (w : Bits) : (clocked m true).eval x w (linear.atSize (x.length+w.length)) =
      some ((m.eval x w w.length).getD false) := by
    rw [linear_at]
    exact (clocked m true).run_mono x w (n:=w.length+1) (by omega) _ _ (data_eval m forward x w)
  constructor
  · rintro ⟨w,len,yes⟩
    exact ⟨w,len,by rw [clock,yes]; rfl⟩
  · rintro ⟨w,len,yes⟩
    rw [clock] at yes
    exact ⟨w,len,(getD_true _).mp (Option.some.inj yes)⟩

theorem forward_language_in_np (m : Machine) (forward : ForwardCert m) (b : Bound) :
    InNP (ForwardLanguage m b) := ⟨b,clocked m true,linear,data_verifies m forward b⟩

/-- Regardless of the source table or data mode, the constructed machine
    has one unit of fuel per remaining certificate bit. -/
theorem clocked_run_total (m : Machine) (data : Bool) (x w ws : Bits)
    (c : Config m.q) (extra : Nat) (rd : Reads (load w) c.cert ws) :
    ∃ a, (clocked m data).run x w (ws.length+1+extra) c = some a := by
  induction ws generalizing c with
  | nil =>
    have blank : load w c.cert = none := rd.head
    exact ⟨false,by rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
      Machine.run.eq_2 (clocked m data)]; simp [blank]⟩
  | cons bit ws ih =>
    have read : load w c.cert = some bit := rd.head
    have rest : Reads (load w) (c.cert+1) ws := rd.tail
    rw [show (bit::ws).length+1+extra = (ws.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (clocked m data),read]
    simp only [clocked]
    cases step : m.transition c.state (load x c.input)
        (if data then some bit else none) (c.work c.head) with
    | halt b => exact ⟨b,rfl⟩
    | step u v di dj dk => exact ih _ rest

theorem clocked_total (m : Machine) (data : Bool) : Total (clocked m data) linear := by
  intro x w
  rw [linear_at,show x.length+w.length+1 = w.length+1+x.length by omega]
  exact clocked_run_total m data x w w {state:=m.start} x.length (reads_load w)

/-- Test only the hard-language obstructions. Global halting is guaranteed
    by construction, even for a source table which fails to terminate. -/
def FuelWorks (v : Machine) (data : Bool) (b : Bound) (r t : Nat) : Prop :=
  ∀ m ∈ Control.pool r, ∃ x ∈ Prefix.words t, r < x.length ∧
    ¬ CorrectAt m (budget r) (Criterion.Project (clocked v data) linear b) x

def FuelTrial (s : Nat) (data : Bool) (b : Bound) (r t : Nat) : Prop :=
  ∃ v ∈ Control.pool s, FuelWorks v data b r t

instance (v : Machine) (data : Bool) (b : Bound) (r t : Nat) :
    Decidable (FuelWorks v data b r t) := by
  unfold FuelWorks CorrectAt
  infer_instance

instance (s : Nat) (data : Bool) (b : Bound) (r t : Nat) :
    Decidable (FuelTrial s data b r t) := by
  unfold FuelTrial
  infer_instance

theorem fuelWorks_iff_works (v : Machine) (data : Bool) (b : Bound) (r t : Nat) :
    FuelWorks v data b r t ↔ Criterion.Works (clocked v data) linear b r t := by
  constructor
  · intro h
    exact ⟨(Criterion.halts_iff _ _).mp (clocked_total v data) _,h⟩
  · exact And.right

/-- Unlike a generic finite trial, this one is monotone in its horizon
    immediately, without needing an unknown halting cutoff H. -/
theorem fuelTrial_up {s : Nat} {data : Bool} {b : Bound} {r t T : Nat}
    (h : FuelTrial s data b r t) (le : t ≤ T) :
    FuelTrial s data b r T := by
  obtain ⟨v,hv,works⟩ := h
  exact ⟨v,hv,(fuelWorks_iff_works _ _ _ _ _).mpr
    (Criterion.works_up_of_total (clocked_total v data)
      ((fuelWorks_iff_works _ _ _ _ _).mp works) le)⟩

/-- The reduction adds no states and requires no halting assumption. -/
theorem fuelTrial_to_trial {s : Nat} {data : Bool} {b : Bound} {r t : Nat}
    (h : FuelTrial s data b r t) : Criterion.Trial s linear b r t := by
  obtain ⟨v,hv,works⟩ := h
  exact ⟨clocked v data, (Control.mem_pool s (clocked v data)).mpr ((Control.mem_pool s v).mp hv),(fuelWorks_iff_works _ _ _ _ _).mp works⟩

/-- A sufficient (not known necessary) separation strategy with an
    intrinsically total linear verifier and a polynomial fuel certificate. -/
theorem separation_of_fuel_trials {s : Nat} {data : Bool} {b : Bound}
    (h : ∀ r, ∃ t, FuelTrial s data b r t) : ¬ PEqualsNP :=
  Criterion.separation_iff_trials.mpr
    ⟨s,linear,b,fun r => by obtain ⟨t,yes⟩ := h r; exact ⟨t,fuelTrial_to_trial yes⟩⟩

/-- Exact interpretation of the new criterion: a single total fuelled
    verifier defeats all polynomial deciders. -/
theorem fuel_trials_iff_separator (s : Nat) (data : Bool) (b : Bound) :
    (∀ r, ∃ t, FuelTrial s data b r t) ↔
      ∃ v ∈ Control.pool s, ¬ InP (Criterion.Project (clocked v data) linear b) := by
  constructor
  · intro h
    have each (r : Nat) : ∃ v ∈ Control.pool s, ∃ t, FuelWorks v data b r t := by
      obtain ⟨t,v,hv,yes⟩ := h r
      exact ⟨v,hv,t,yes⟩
    obtain ⟨v,hv,hi⟩ := Criterion.cofinal (Control.pool s)
      (fun v r => ∃ t, FuelWorks v data b r t) each
    have hi' (n : Nat) : ∃ r, n ≤ r ∧ ∃ t, Criterion.Works (clocked v data) linear b r t := by
      obtain ⟨r,le,t,yes⟩ := hi n
      exact ⟨r,le,t,(fuelWorks_iff_works _ _ _ _ _).mp yes⟩
    exact ⟨v,hv,(Criterion.cofinal_separates (clocked v data) linear b hi').2⟩
  · rintro ⟨v,hv,no⟩ r
    have verifies : Verifies (clocked v data) linear b
        (Criterion.Project (clocked v data) linear b) :=
      ⟨clocked_total v data,Criterion.project_spec _ _ _⟩
    obtain ⟨t,works⟩ := Criterion.works_of_defeats verifies
      ((outside_iff_defeats _).mp no r)
    exact ⟨t,v,hv,(fuelWorks_iff_works _ _ _ _ _).mpr works⟩

private abbrev partialSource : Machine where
  q := 1
  start := 0
  transition := fun s a _ d =>
    if a = some true then .halt true else .step s d .stay .stay .stay

#guard partialSource.eval [false] [] 20 == none
#guard (clocked partialSource false).eval [false] [true,true] 3 == some false
#guard (clocked partialSource false).eval [true] [false] 2 == some true
#guard (clocked partialSource false).eval [true] [] 1 == some false
#guard (clocked partialSource true).eval [false] [false,false] 3 == some false

end PvsNP.Fuelled
