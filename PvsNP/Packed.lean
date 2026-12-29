import PvsNP.Fuelled

/-!
A certificate encoding with a distinct end-of-data marker and trailing fuel.
The source may continue reading virtual blanks after its actual data ends.
All resource accounting uses transitions of the original machine model.
-/
set_option autoImplicit false
namespace PvsNP.Packed
open Fuelled (ForwardCert getD_true)
open Lookup (Reads reads_load)

inductive Phase where
  | ready | bit | blank

abbrev States (q : Nat) := q + (q + q)

def tag {q : Nat} (p : Phase) (s : Fin q) : Fin (States q) :=
  match p with
  | .ready => Fin.castAdd (q+q) s
  | .bit => Fin.natAdd q (Fin.castAdd q s)
  | .blank => Fin.natAdd q (Fin.natAdd q s)

def untag {q : Nat} (s : Fin (States q)) : Phase × Fin q :=
  Fin.addCases (fun a => (.ready,a))
    (Fin.addCases (fun a => (.bit,a)) (fun a => (.blank,a))) s

@[simp] theorem untag_tag {q : Nat} (p : Phase) (s : Fin q) :
    untag (tag p s) = (p,s) := by
  cases p <;> simp only [tag,untag,Fin.addCases_left,Fin.addCases_right]

def execute {q : Nat} (p : Phase) : Action q → Action (States q)
  | .halt b => .halt b
  | .step s d i _ k => .step (tag p s) d i .right k

abbrev packed (m : Machine) : Machine where
  q := States m.q
  start := tag .ready m.start
  transition := fun s a w d =>
    let (p,u) := untag s
    match w with
    | none => .halt false
    | some b =>
      match p with
      | .ready => .step (tag (if b then .blank else .bit) u) d .stay .right .stay
      | .bit => execute .ready (m.transition u a (some b) d)
      | .blank => execute .blank (m.transition u a none d)

def lift {q : Nat} (p : Phase) (c : Config q) (i : Int) :
    Config (States q) :=
  {state := tag p c.state, input := c.input, cert := i, head := c.head, work := c.work}

theorem advance_marker {q : Nat} (p t : Phase) (c : Config q) (i : Int) :
    (lift p c i).advance (tag t c.state) (c.work c.head) .stay .right .stay =
      lift t c (i+1) := by
  simp [lift,Config.advance,Move.apply]
  funext z
  by_cases h : z = c.head <;> simp [h]

/-- Digit pairs 0b supply data; a single 1 ends the data. The remaining
    physical bits are fuel and do not stand for source data. Incomplete
    final pairs are ignored (and cannot supply another source step). -/
def payload : Bits → Bits
  | false :: b :: rest => b :: payload rest
  | _ => []

def fuel : Bits → Nat
  | false :: _ :: rest => 1 + fuel rest
  | true :: rest => rest.length
  | _ => 0

theorem fuel_le (w : Bits) : fuel w ≤ w.length := by
  induction w using fuel.induct with
  | case1 b rest ih => simp [fuel]; omega
  | case2 rest => simp [fuel]
  | case3 w h1 h2 => rw [fuel.eq_3 _ h1 h2]; omega

/-- Once the marker has been seen, the remainder of the source certificate
    is blank; no bit of the physical padding is interpreted as data. -/
theorem blank_run (m : Machine) (forward : ForwardCert m) (x w v ws : Bits)
    (c : Config m.q) (i : Int) (extra : Nat)
    (rd : Reads (load w) i ws) (src : Reads (load v) c.cert []) :
    (packed m).run x w (ws.length+1+extra) (lift .blank c i) =
      some ((m.run x v ws.length c).getD false) := by
  induction ws generalizing c i with
  | nil =>
    have h := rd.head
    rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
      Machine.run.eq_2 (packed m)]
    simp [lift,h,Machine.run]
  | cons b ws ih =>
    have h := rd.head
    have sb : load v c.cert = none := src.head
    rw [show (b::ws).length+1+extra = (ws.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (packed m), show (b::ws).length = ws.length+1 from rfl,
      Machine.run.eq_2 m,sb]
    simp only [lift,h,List.head?_cons,untag_tag]
    cases step : m.transition c.state (load x c.input) none (c.work c.head) with
    | halt a => rfl
    | step s d di dj dk =>
      have right := forward _ _ _ _ _ _ _ _ _ step
      subst dj
      change (packed m).run x w (ws.length+1+extra)
        (lift .blank (c.advance s d di .right dk) (i+1)) = _
      exact ih _ _ rd.tail src.tail

/-- For every physical word, including malformed/truncated input, the
    machine simulates the source with exactly the decoded data and fuel. -/
theorem ready_run (m : Machine) (forward : ForwardCert m) (x w v ws : Bits)
    (c : Config m.q) (i : Int) (extra : Nat)
    (rd : Reads (load w) i ws) (src : Reads (load v) c.cert (payload ws)) :
    (packed m).run x w (ws.length+1+extra) (lift .ready c i) =
      some ((m.run x v (fuel ws) c).getD false) := by
  induction ws using fuel.induct generalizing c i with
  | case1 b rest ih =>
    have h : load w i = some false := rd.head
    have h2 : load w (i+1) = some b := rd.tail.head
    have h3 : Reads (load w) (i+1+1) rest := rd.tail.tail
    have sb : load v c.cert = some b := by simpa [payload] using src.head
    rw [show (false::b::rest).length+1+extra = ((rest.length+1+extra)+1)+1 by simp; omega,
      Machine.run.eq_2 (packed m)]
    simp only [lift,h,untag_tag]
    rw [show (if false then Phase.blank else Phase.bit) = Phase.bit from rfl]
    change (packed m).run x w ((rest.length+1+extra)+1)
      ((lift .ready c i).advance (tag .bit c.state) (c.work c.head) .stay .right .stay) = _
    rw [advance_marker,Machine.run.eq_2 (packed m)]
    simp only [lift,h2,untag_tag,fuel, Nat.add_comm 1 (fuel rest)]
    rw [Machine.run.eq_2 m,sb]
    cases step : m.transition c.state (load x c.input) (some b) (c.work c.head) with
    | halt a => rfl
    | step s d di dj dk =>
      have right := forward _ _ _ _ _ _ _ _ _ step
      subst dj
      change (packed m).run x w (rest.length+1+extra)
        (lift .ready (c.advance s d di .right dk) (i+1+1)) = _
      exact ih _ _ h3 src.tail
  | case2 rest =>
    have h : load w i = some true := rd.head
    rw [show (true::rest).length+1+extra = (rest.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (packed m)]
    simp only [lift,h,untag_tag]
    change (packed m).run x w (rest.length+1+extra)
      ((lift .ready c i).advance (tag .blank c.state) (c.work c.head) .stay .right .stay) = _
    rw [advance_marker]
    exact blank_run m forward x w v rest c (i+1) extra rd.tail src
  | case3 ws h1 h2 =>
    cases ws with
    | nil =>
      have h : load w i = none := rd.head
      rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
        Machine.run.eq_2 (packed m)]
      simp [lift,h,fuel,Machine.run]
    | cons a rest =>
      cases a with
      | true => exact (h2 rest rfl).elim
      | false =>
        cases rest with
        | cons b rest => exact (h1 b rest rfl).elim
        | nil =>
          have h : load w i = some false := rd.head
          have h2 : load w (i+1) = none := rd.tail.head
          rw [show ([false] : Bits).length+1+extra = (extra+1)+1 by simp; omega,
            Machine.run.eq_2 (packed m)]
          simp only [lift,h,untag_tag]
          change (packed m).run x w (extra+1)
            ((lift .ready c i).advance (tag .bit c.state) (c.work c.head) .stay .right .stay) = _
          rw [advance_marker,Machine.run.eq_2 (packed m)]
          simp [lift,h2,fuel,Machine.run]

theorem packed_eval (m : Machine) (forward : ForwardCert m) (x w : Bits) :
    (packed m).eval x w (w.length+1) =
      some ((m.eval x (payload w) (fuel w)).getD false) :=
  ready_run m forward x w (payload w) w {state:=m.start} 0 0 (reads_load w) (reads_load (payload w))

/-- Each nonhalting transition consumes one physical bit, even if the
    original source has arbitrary certificate-head movements. -/
theorem packed_forward (m : Machine) : ForwardCert (packed m) := by
  intro s a w d u v di dj dk h
  cases w with
  | none => simp [packed] at h
  | some bit =>
    change (match untag s with
      | (p,z) => match p with
        | .ready => Action.step (tag (if bit then .blank else .bit) z) d .stay .right .stay
        | .bit => execute .ready (m.transition z a (some bit) d)
        | .blank => execute .blank (m.transition z a none d)) = .step u v di dj dk at h
    cases hs : untag s with
    | mk p z =>
      rw [hs] at h
      cases p with
      | ready =>
        cases h
        rfl
      | bit =>
        cases ht : m.transition z a (some bit) d <;> simp [ht,execute] at h
        exact h.2.2.2.1.symm
      | blank =>
        cases ht : m.transition z a none d <;> simp [ht,execute] at h
        exact h.2.2.2.1.symm

theorem packed_run_total (m : Machine) (x w ws : Bits)
    (c : Config (packed m).q) (extra : Nat) (rd : Reads (load w) c.cert ws) :
    ∃ a, (packed m).run x w (ws.length+1+extra) c = some a := by
  induction ws generalizing c with
  | nil =>
    have h : load w c.cert = none := rd.head
    rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
      Machine.run.eq_2 (packed m)]
    exact ⟨false,by cases c.state using Fin.addCases <;> simp [packed,h]⟩
  | cons b ws ih =>
    have h : load w c.cert = some b := rd.head
    rw [show (b::ws).length+1+extra = (ws.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (packed m),h]
    cases step : (packed m).transition c.state (load x c.input) (some b) (c.work c.head) with
    | halt a => exact ⟨a,rfl⟩
    | step s d di dj dk =>
      have right := packed_forward m _ _ _ _ _ _ _ _ _ step
      subst dj
      exact ih _ rd.tail

theorem packed_total (m : Machine) : Total (packed m) linear := by
  intro x w
  rw [linear_at,show x.length+w.length+1 = w.length+1+x.length by omega]
  exact packed_run_total m x w w {state:=(packed m).start} x.length (reads_load w)

/-- Produce exactly the desired source data, followed by n blank-source
    cycles. The padding values are immaterial. -/
def pack (w : Bits) (n : Nat) : Bits :=
  match w with
  | [] => true :: List.replicate n false
  | b :: rest => false :: b :: pack rest n

@[simp] theorem payload_pack (w : Bits) (n : Nat) : payload (pack w n) = w := by
  induction w <;> simp [pack,payload, *]

@[simp] theorem fuel_pack (w : Bits) (n : Nat) : fuel (pack w n) = w.length+n := by
  induction w <;> simp [pack,fuel, *] <;> omega

@[simp] theorem length_pack (w : Bits) (n : Nat) : (pack w n).length = 2*w.length+1+n := by
  induction w <;> simp [pack, *] <;> omega

theorem payload_length (w : Bits) : (payload w).length ≤ w.length := by
  induction w using fuel.induct with
  | case1 b rest ih => simp [payload]; omega
  | case2 rest => simp [payload]
  | case3 w h1 h2 => rw [payload.eq_2 _ h1]; simp

theorem eval_transport (m : Machine) (forward : ForwardCert m) (x w : Bits)
    (n : Nat) : (packed m).eval x (pack w n) (2*w.length+n+2) =
      some ((m.eval x w (w.length+n)).getD false) := by
  have eq := packed_eval m forward x (pack w n)
  rw [length_pack,payload_pack,fuel_pack] at eq
  rw [show 2*w.length+n+2 = 2*w.length+1+n+1 by omega]
  exact eq

/-- Every bounded source acceptance can be reproduced with at most
    two physical bits per source-data bit plus the clock and the marker. -/
theorem transport_accepts (m : Machine) (forward : ForwardCert m)
    (x w : Bits) {n : Nat} (yes : m.eval x w n = some true) :
    (packed m).eval x (pack w n) (2*w.length+n+2) = some true := by
  rw [eval_transport m forward x w n]
  have src : m.eval x w (w.length+n) = some true :=
    m.run_mono x w (n:=n) (by omega) _ _ yes
  rw [src]
  rfl

/-- The converse needs no condition on the physical encoding, only the
    source's forward-head property. Every accepting word yields an actual
    source witness and a genuine source accepting computation. -/
theorem extract_acceptance (m : Machine) (forward : ForwardCert m)
    (x z : Bits) (yes : (packed m).eval x z (z.length+1) = some true) :
    m.eval x (payload z) (fuel z) = some true := by
  rw [packed_eval m forward] at yes
  exact (getD_true _).mp (Option.some.inj yes)

/-- Explicit polynomial size bound for the packed certificate. -/
def packedSize (b p : Bound) : Bound :=
  ⟨2*b.c+1+p.c*(b.c+1)^p.k, b.k+(b.k+1)*p.k⟩

theorem packedSize_le (b p : Bound) (n l : Nat) (hl : l ≤ b.atSize n) :
    2*l+1+p.atSize (n+l) ≤ (packedSize b p).atSize n := by
  let N := n+1
  let K := b.k+(b.k+1)*p.k
  have pos : 0 < N := by omega
  have one : 1 ≤ N^K := Nat.one_le_pow _ _ pos
  have h₁ : N ≤ N^(b.k+1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right pos (by omega : 1 ≤ b.k+1)
  have h₂ : N^b.k ≤ N^(b.k+1) := Nat.pow_le_pow_right pos (by omega)
  have h₃ : n+l+1 ≤ (b.c+1)*N^(b.k+1) := by
    have h₄ := Nat.mul_le_mul_left b.c h₂
    change l ≤ b.c*N^b.k at hl
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have htime : p.atSize (n+l) ≤ p.c*(b.c+1)^p.k*N^K := by
    unfold Bound.atSize
    calc
      p.c*(n+l+1)^p.k ≤ p.c*((b.c+1)*N^(b.k+1))^p.k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ _)
      _ = p.c*(b.c+1)^p.k*N^((b.k+1)*p.k) := by
        rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]
      _ ≤ p.c*(b.c+1)^p.k*N^K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by dsimp [K]; omega))
  have hlen : l ≤ b.c*N^K := by
    exact Nat.le_trans hl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by dsimp [K]; omega)))
  change 2*l+1+p.atSize (n+l) ≤ (2*b.c+1+p.c*(b.c+1)^p.k)*N^K
  rw [Nat.add_mul, Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

/-- A useful sufficient hypothesis for sound transport: source acceptance
    at any certificate length and any finite time implies membership.
    This is stronger than the ordinary bounded-witness Verifies predicate. -/
def GlobalSound (m : Machine) (L : Language) : Prop :=
  ∀ x w n, m.eval x w n = some true → L x

/-- For globally sound forward verifiers, the encoding converts arbitrary
    polynomial verification time to a linear clock on the padded input.
    The certificate remains polynomial in the original input length. -/
theorem transport_verifier {m : Machine} {p b : Bound} {L : Language}
    (forward : ForwardCert m) (sound : GlobalSound m L) (v : Verifies m p b L) :
    Verifies (packed m) linear (packedSize b p) L := by
  refine ⟨packed_total m,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w,len,yes⟩ := (v.2 x).mp hx
    let n := p.atSize (x.length+w.length)
    let z := pack w n
    have hz : z.length ≤ (packedSize b p).atSize x.length := by
      simp only [z,length_pack,n]
      exact packedSize_le b p x.length w.length len
    have run : (packed m).eval x z (z.length+1) = some true := by
      change (packed m).eval x (pack w n) ((pack w n).length+1) = some true
      rw [length_pack,show 2*w.length+1+n+1 = 2*w.length+n+2 by omega]
      exact transport_accepts m forward x w yes
    refine ⟨z,hz,?_⟩
    rw [linear_at]
    exact (packed m).run_mono x z (n:=z.length+1) (by omega) _ _ run
  · rintro ⟨z,_,yes⟩
    have clock : (packed m).eval x z (linear.atSize (x.length+z.length)) =
        some ((m.eval x (payload z) (fuel z)).getD false) := by
      rw [linear_at]
      exact (packed m).run_mono x z (n:=z.length+1) (by omega) _ _ (packed_eval m forward x z)
    rw [clock] at yes
    exact sound x (payload z) (fuel z) ((getD_true _).mp (Option.some.inj yes))

/-- The finite separation test for packed verifiers needs no halting
    predicate. The machine is already total by construction. -/
def PackedWorks (v : Machine) (b : Bound) (r t : Nat) : Prop :=
  ∀ m ∈ Control.pool r, ∃ x ∈ Prefix.words t, r < x.length ∧
    ¬ CorrectAt m (budget r) (Criterion.Project (packed v) linear b) x

instance (v : Machine) (b : Bound) (r t : Nat) : Decidable (PackedWorks v b r t) := by
  unfold PackedWorks CorrectAt
  infer_instance

theorem packedWorks_iff (v : Machine) (b : Bound) (r t : Nat) :
    PackedWorks v b r t ↔ Criterion.Works (packed v) linear b r t := by
  constructor
  · intro h
    exact ⟨(Criterion.halts_iff _ _).mp (packed_total v) _,h⟩
  · exact And.right

theorem packedWorks_up {v : Machine} {b : Bound} {r t T : Nat}
    (h : PackedWorks v b r t) (le : t ≤ T) : PackedWorks v b r T :=
  (packedWorks_iff _ _ _ _).mpr (Criterion.works_up_of_total (packed_total v)
    ((packedWorks_iff _ _ _ _).mp h) le)

/-- For a fixed source and certificate bound, the obstruction test is exact. -/
theorem packed_separator_iff (v : Machine) (b : Bound) :
    (∀ r, ∃ t, PackedWorks v b r t) ↔
      ¬ InP (Criterion.Project (packed v) linear b) := by
  constructor
  · intro h
    have cofinal : ∀ n, ∃ r, n ≤ r ∧ ∃ t, Criterion.Works (packed v) linear b r t := by
      intro n
      obtain ⟨t,works⟩ := h n
      exact ⟨n,Nat.le_refl _,t,(packedWorks_iff _ _ _ _).mp works⟩
    exact (Criterion.cofinal_separates (packed v) linear b cofinal).2
  · intro h r
    have ver : Verifies (packed v) linear b (Criterion.Project (packed v) linear b) :=
      ⟨packed_total v, Criterion.project_spec _ _ _⟩
    obtain ⟨t,works⟩ := Criterion.works_of_defeats ver ((outside_iff_defeats _).mp h r)
    exact ⟨t,(packedWorks_iff _ _ _ _).mpr works⟩

private abbrev endReader : Machine where
  q := 1
  start := 0
  transition := fun s _ w d =>
    match w with
    | none => .halt true
    | some _ => .step s d .stay .right .stay

theorem endReader_forward : ForwardCert endReader := by
  intro s a w d u v di dj dk h
  cases w <;> cases h <;> rfl

#guard endReader.eval [] [true,false] 3 == some true
#guard (Fuelled.clocked endReader true).eval [] [true,false] 3 == some false
#guard (packed endReader).eval [] (pack [true,false] 1) 7 == some true
#guard (packed endReader).eval [] [false,true,false] 4 == some false
#guard (packed endReader).eval [] [true,true] 3 == some true
#guard payload (pack [true,false,true] 8) == [true,false,true]
#guard fuel (pack [true,false,true] 8) == 11

end PvsNP.Packed
