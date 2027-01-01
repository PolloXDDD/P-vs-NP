import PvsNP.ResolutionTraceComplete

/-! Complete complement verifier on arbitrary words. The five-state
syntax validator accepts malformed inputs immediately (its rejection
is redirected to accept). On canonical inputs its clean work tape
and right-blank input head are proved. A charged rewind restores the
input head to zero, then the verified rectangular trace verifier
runs from the original initial configuration. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open Lookup (Reads reads_load)

def fstate (m : Machine) (s : Fin 5) : Fin (6+m.q) :=
  ⟨s.val,by omega⟩
def rewindState (m : Machine) : Fin (6+m.q) := ⟨5,by omega⟩
def rstate (m : Machine) (s : Fin m.q) : Fin (6+m.q) :=
  ⟨6+s.val,by omega⟩

def frontAction (m : Machine) : Action 5 → Action (6+m.q)
  | .halt false => .halt true
  | .halt true => .step (rewindState m) none .left .stay .stay
  | .step s b i j k => .step (fstate m s) b i j k

def rearAction (m : Machine) : Action m.q → Action (6+m.q)
  | .halt b => .halt b
  | .step s b i j k => .step (rstate m s) b i j k

abbrev combined (m : Machine) : Machine where
  q := 6+m.q
  start := fstate m Syntax.machine.start
  transition s a w v :=
    if h : s.val<5 then frontAction m (Syntax.machine.transition ⟨s.val,h⟩ a w v)
    else if s.val=5 then
      match a with
      | none => .step (rstate m m.start) none .right .stay .stay
      | some _ => .step (rewindState m) none .left .stay .stay
    else rearAction m (m.transition ⟨s.val-6,by have hq := m.start.isLt; omega⟩ a w v)

theorem front_query (m : Machine) (s : Fin 5) (a w v : Symbol) :
    (combined m).transition (fstate m s) a w v=frontAction m (Syntax.machine.transition s a w v) := by
  simp [combined,fstate,s.isLt]

theorem rear_query (m : Machine) (s : Fin m.q) (a w v : Symbol) :
    (combined m).transition (rstate m s) a w v=rearAction m (m.transition s a w v) := by
  have h : ¬6+s.val<5 := by omega
  have h' : 6+s.val≠5 := by omega
  simp [combined,rstate,h,h']

theorem rewind_query (m : Machine) (a w v : Symbol) :
    (combined m).transition (rewindState m) a w v=
      match a with
      | none => .step (rstate m m.start) none .right .stay .stay
      | some _ => .step (rewindState m) none .left .stay .stay := by
  rfl

def frontConfig (m : Machine) (c : Config 5) : Config (6+m.q) :=
  ⟨fstate m c.state,c.input,c.cert,c.head,c.work⟩

def rearConfig (m : Machine) (c : Config m.q) : Config (6+m.q) :=
  ⟨rstate m c.state,c.input,c.cert,c.head,c.work⟩

def rewindConfig (m : Machine) (i : Int) : Config (6+m.q) :=
  {state := rewindState m,input := i}

theorem rear_advance (m : Machine) (c : Config m.q) (s : Fin m.q) (b : Symbol) (i j k : Move) :
    (rearConfig m c).advance (rstate m s) b i j k=rearConfig m (c.advance s b i j k) := rfl

theorem front_advance (m : Machine) (c : Config 5) (s : Fin 5) (b : Symbol) (i j k : Move) :
    (frontConfig m c).advance (fstate m s) b i j k=frontConfig m (c.advance s b i j k) := rfl

theorem rear_run (m : Machine) (x w : Bits) (fuel : Nat) (c : Config m.q) :
    (combined m).run x w fuel (rearConfig m c)=m.run x w fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Machine.run,Machine.run]
    have st : (rearConfig m c).state=rstate m c.state := rfl
    have ip : (rearConfig m c).input=c.input := rfl
    have cp : (rearConfig m c).cert=c.cert := rfl
    have rd : (rearConfig m c).work (rearConfig m c).head=c.work c.head := rfl
    rw [st,ip,cp,rd,rear_query]
    cases m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt => rfl
    | step s b i j k =>
      change (combined m).run x w n ((rearConfig m c).advance _ _ _ _ _)=_
      rw [rear_advance]
      exact ih _

theorem blank_update (i : Int) :
    (fun z : Int => if z=i then (none:Symbol) else none)=(fun _ => none) := by
  funext z; split <;> rfl

theorem rewind_left (m : Machine) (i : Int) :
    (rewindConfig m i).advance (rewindState m) none .left .stay .stay=rewindConfig m (i-1) := by
  simp [rewindConfig,Config.advance,Move.apply]
  exact blank_update 0

theorem rewind_end (m : Machine) :
    (rewindConfig m (-1)).advance (rstate m m.start) none .right .stay .stay=
      rearConfig m {state := m.start} := by
  simp [rewindConfig,rearConfig,Config.advance,Move.apply]
  exact blank_update 0

theorem front_end (m : Machine) (i : Int) :
    (frontConfig m (Syntax.config .fresh i)).advance (rewindState m) none .left .stay .stay=
      rewindConfig m (i-1) := by
  simp [frontConfig,Syntax.head,Syntax.count,Syntax.marker_zero,
    rewindConfig,Config.advance,Move.apply]

theorem rewind_run (m : Machine) (x w : Bits) (k fuel : Nat) (hk : k≤x.length) :
    (combined m).run x w (k+1+fuel) (rewindConfig m ((k:Int)-1))=m.eval x w fuel := by
  induction k with
  | zero =>
    rw [show 0+1+fuel=fuel+1 by omega,Machine.run]
    have e : load x (((0:Nat):Int)-1)=none := by simp [load]
    have st : (rewindConfig m (((0:Nat):Int)-1)).state=rewindState m := rfl
    have ip : (rewindConfig m (((0:Nat):Int)-1)).input=((0:Nat):Int)-1 := rfl
    rw [st,ip,e,rewind_query]
    change (combined m).run x w fuel ((rewindConfig m (-1)).advance _ _ _ _ _)=_
    rw [rewind_end]
    exact rear_run m x w fuel _
  | succ k ih =>
    rw [show k+1+1+fuel=(k+1+fuel)+1 by omega,Machine.run]
    have lt : k<x.length := by omega
    have e : load x (((k+1:Nat):Int)-1)=some x[k] := by simp [load,lt]
    have st : (rewindConfig m (((k+1:Nat):Int)-1)).state=rewindState m := rfl
    have ip : (rewindConfig m (((k+1:Nat):Int)-1)).input=((k+1:Nat):Int)-1 := rfl
    rw [st,ip,e,rewind_query]
    change (combined m).run x w (k+1+fuel) ((rewindConfig m _).advance _ _ _ _ _)=_
    rw [rewind_left,show ((k+1:Nat):Int)-1-1=(k:Int)-1 by omega]
    exact ih (by omega)

theorem front_run (m : Machine) (x w xs : Bits) (s : Syntax.State) (i : Int)
    (extra : Nat) (rd : Reads (load x) i xs) :
    (combined m).run x w (xs.length+1+extra) (frontConfig m (Syntax.config s i))=
      if Syntax.scan s xs then
        (combined m).run x w extra (rewindConfig m (i+(xs.length:Int)-1))
      else some true := by
  induction xs generalizing s i with
  | nil =>
    have rd0 : load x i=none := rd.head
    rw [show ([] : Bits).length+1+extra=extra+1 by simp [Nat.add_comm],Machine.run]
    have st : (frontConfig m (Syntax.config s i)).state=fstate m (Syntax.stateNum s) := rfl
    have ip : (frontConfig m (Syntax.config s i)).input=i := rfl
    have cp : (frontConfig m (Syntax.config s i)).cert=0 := rfl
    have cell : (frontConfig m (Syntax.config s i)).work
        (frontConfig m (Syntax.config s i)).head=Syntax.markers (Syntax.count s) (Syntax.head s) := rfl
    rw [st,ip,cp,cell,rd0,front_query,Syntax.query_end]
    cases s <;> simp only [Syntax.finish,Syntax.scan,frontAction]
    · change (combined m).run x w extra ((frontConfig m (Syntax.config .fresh i)).advance _ _ _ _ _)=_
      rw [front_end]
      simp
    · rfl
    · rfl
    · rfl
    · rfl
  | cons b xs ih =>
    have rd0 : load x i=some b := rd.head
    rw [show (b::xs).length+1+extra=(xs.length+1+extra)+1 by simp; omega,Machine.run]
    have st : (frontConfig m (Syntax.config s i)).state=fstate m (Syntax.stateNum s) := rfl
    have ip : (frontConfig m (Syntax.config s i)).input=i := rfl
    have cp : (frontConfig m (Syntax.config s i)).cert=0 := rfl
    have cell : (frontConfig m (Syntax.config s i)).work
        (frontConfig m (Syntax.config s i)).head=Syntax.markers (Syntax.count s) (Syntax.head s) := rfl
    rw [st,ip,cp,cell,rd0,front_query]
    cases e : Syntax.advance s b with
    | none => rw [Syntax.query_none s b _ e]; simp [frontAction,Syntax.scan,e]
    | some t =>
      rw [Syntax.query_some s t b _ e]
      change (combined m).run x w _ ((frontConfig m (Syntax.config s i)).advance _ _ _ _ _)=_
      rw [front_advance,Syntax.config_step s t b i e,ih t (i+1) rd.tail]
      simp only [Syntax.scan,e,List.length_cons,Int.natCast_add,Int.natCast_one]
      rw [show i+1+(xs.length:Int)-1=i+((xs.length:Int)+1)-1 by omega]

theorem combined_eval (m : Machine) (x w : Bits) (fuel : Nat) :
    (combined m).eval x w (2*x.length+2+fuel)=
      if (Decode.decodeFormula x).isSome then m.eval x w fuel else some true := by
  have init : ({state := (combined m).start} : Config (combined m).q)=
      frontConfig m (Syntax.config .fresh 0) := by
    simp [combined,frontConfig,Syntax.stateNum,Syntax.head,Syntax.count,Syntax.machine,Syntax.marker_zero]
  unfold Machine.eval
  rw [init,show 2*x.length+2+fuel=x.length+1+(x.length+1+fuel) by omega,
    front_run m x w x .fresh 0 (x.length+1+fuel) (reads_load x),Syntax.scan_decode]
  simp only [Int.zero_add]
  rw [rewind_run m x w x.length fuel (Nat.le_refl _)]
  rfl

def verifyComplement (x w : Bits) : Bool :=
  if (Decode.decodeFormula x).isSome then verify x w else true

theorem complement_sound {x w : Bits} (h : verifyComplement x w=true) : ¬LanguageOfCNF x := by
  cases e : Decode.decodeFormula x with
  | none =>
    intro sat
    obtain ⟨f,rfl,_⟩ := (language_exact x).mp sat
    rw [Decode.decode_formulaCode] at e
    contradiction
  | some f =>
    have hc : verify x w=true := by simpa [verifyComplement,e] using h
    obtain ⟨g,gx,unsat⟩ := sound hc
    rw [←gx,language_iff_sat]
    exact unsat

theorem complement_complete {x : Bits} (h : ¬LanguageOfCNF x) :
    ∃ w,verifyComplement x w=true := by
  cases e : Decode.decodeFormula x with
  | none => exact ⟨[],by simp [verifyComplement,e]⟩
  | some f =>
    have ex := Decode.decode_sound e
    rw [←ex,language_iff_sat] at h
    obtain ⟨w,ok⟩ := complete h
    exact ⟨w,by rw [←ex]; simp [verifyComplement,Decode.decode_formulaCode,ok]⟩

theorem complement_iff (x : Bits) :
    (∃ w,verifyComplement x w=true) ↔ ¬LanguageOfCNF x :=
  ⟨fun ⟨_,h⟩ => complement_sound h,complement_complete⟩

theorem complement_machine :
    ∃ (m : Machine) (p : Bound),∀ x w,
      m.eval x w (p.atSize (x.length+w.length))=some (verifyComplement x w) := by
  obtain ⟨m,p,e⟩ := machine
  let q : Bound := ⟨p.c+2,max 1 p.k⟩
  refine ⟨combined m,q,fun x w => ?_⟩
  let n := x.length+w.length
  have a : n+1≤(n+1)^max 1 p.k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left 1 p.k)
  have b := Nat.mul_le_mul_left p.c (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right 1 p.k))
  have bound : 2*x.length+2+p.atSize n≤q.atSize n := by
    change 2*x.length+2+p.c*(n+1)^p.k≤(p.c+2)*(n+1)^max 1 p.k
    rw [Nat.add_mul]
    dsimp [n] at a b ⊢
    omega
  have exactRun : (combined m).eval x w (2*x.length+2+p.atSize n)=some (verifyComplement x w) := by
    rw [combined_eval,e]
    cases h : Decode.decodeFormula x <;> simp [verifyComplement,h]
  exact (combined m).run_mono x w bound _ _ exactRun

/-- The actual total finite machine recognizes the complement with
unrestricted certificates and a uniform polynomial in the combined
word lengths. Only a polynomial certificate-length bound is missing
for NP membership. -/
theorem machine_certificate_relation :
    ∃ (m : Machine) (p : Bound),Total m p ∧
      ∀ x,¬LanguageOfCNF x ↔ ∃ w : Bits,
        m.eval x w (p.atSize (x.length+w.length))=some true := by
  obtain ⟨m,p,e⟩ := complement_machine
  refine ⟨m,p,fun x w => ⟨_,e x w⟩,?_⟩
  intro x
  rw [←complement_iff x]
  constructor
  · rintro ⟨w,yes⟩
    exact ⟨w,(e x w).trans (congrArg some yes)⟩
  · rintro ⟨w,yes⟩
    exact ⟨w,Option.some.inj ((e x w).symm.trans yes)⟩

/-- Conditional membership: only the uniform proof-size bound is
missing now. The actual polynomial checking machine is proved. -/
theorem complement_inNP_of_short (size : Bound)
    (short : ∀ x,¬LanguageOfCNF x→∃ w : Bits,w.length≤size.atSize x.length ∧ verifyComplement x w=true) :
    InNP (fun x => ¬LanguageOfCNF x) := by
  obtain ⟨m,p,eq⟩ := complement_machine
  refine ⟨size,m,p,fun x w => ⟨_,eq x w⟩,?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨w,len,ok⟩ := short x h
    exact ⟨w,len,(eq x w).trans (congrArg some ok)⟩
  · rintro ⟨w,_,h⟩
    exact complement_sound (Option.some.inj ((eq x w).symm.trans h))

end PvsNP.CNF.ResolutionProof.Trace
