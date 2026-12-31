import PvsNP.CNFSyntax

/-! Five-state deterministic syntax validator in the original
finite transition model. The work tape contains n markers, not
an unbounded integer in finite control. Each nonhalting query
consumes exactly one input bit. -/
set_option autoImplicit false
namespace PvsNP.CNF.Syntax
open Lookup (Reads reads_load)

def stateNum : State → Fin 5
  | .fresh => 0
  | .inside => 1
  | .sign => 2
  | .forward _ => 3
  | .backward _ => 4

abbrev machine : Machine where
  q := 5
  start := 0
  transition s a _ v :=
    match a with
    | none => .halt (s==0)
    | some b =>
      if s==0 || s==1 then .step (if b then 2 else 0) none .right .stay .stay
      else if s==2 then .step 3 none .right .stay .stay
      else if s==3 then
        if b then .step 3 (some true) .right .stay .right
        else .step 4 none .right .stay .left
      else
        if b then
          if v==some true then .step 4 none .right .stay .left else .halt false
        else
          if v.isNone then .step 1 none .right .stay .right else .halt false

def markers (n : Nat) : Tape := fun z => if 0≤z ∧ z<(n:Int) then some true else none

def head : State → Int
  | .forward n => n
  | .backward n => (n:Int)-1
  | _ => 0

def count : State → Nat
  | .forward n => n
  | .backward n => n
  | _ => 0

abbrev config (s : State) (i : Int) : Config 5 :=
  ⟨stateNum s,i,0,head s,markers (count s)⟩

theorem marker_zero : markers 0=(fun _ => none) := by
  funext z; unfold markers; split <;> first | rfl | omega

theorem marker_right (n : Nat) : markers n n=none := by simp [markers]

theorem marker_left : markers 0 (-1)=none := by simp [markers]

theorem marker_top (n : Nat) : markers (n+1) ((n+1:Nat)-1)=some true := by
  simp [markers]; omega

theorem marker_top_int (n : Nat) : markers (n+1) (((n+1:Nat):Int)-1)=some true := by
  simp [markers]; omega

/-- Writing one marker extends the occupied interval by exactly one. -/
theorem write_next (n : Nat) :
    (fun z : Int => if z=(n:Int) then some true else markers n z)=markers (n+1) := by
  funext z
  unfold markers
  by_cases e : z=(n:Int)
  · subst z; simp; omega
  · rw [ite_eq_right e]
    have h : (0≤z ∧ z<(n:Int)) ↔ (0≤z ∧ z<((n+1:Nat):Int)) := by omega
    simp only [h]

theorem clear_last (n : Nat) :
    (fun z : Int => if z=((n+1:Nat):Int)-1 then none else markers (n+1) z)=markers n := by
  funext z
  have eq : ((n+1:Nat):Int)-1=(n:Int) := by omega
  rw [eq]
  unfold markers
  by_cases e : z=(n:Int)
  · subst z; simp
  · rw [ite_eq_right e]
    have h : (0≤z ∧ z<((n+1:Nat):Int)) ↔ (0≤z ∧ z<(n:Int)) := by omega
    simp only [h]

theorem blank_write (n : Nat) (i : Int) (h : markers n i=none) :
    (fun z : Int => if z=i then none else markers n z)=markers n := by
  funext z
  by_cases e : z=i <;> simp [e,h]

def writeSymbol (s : State) (b : Bool) : Symbol :=
  match s,b with
  | .forward _,true => some true
  | _,_ => none

def motion (s : State) (b : Bool) : Move :=
  match s,b with
  | .forward _,true => .right
  | .forward _,false => .left
  | .backward _,true => .left
  | .backward _,false => .right
  | _,_ => .stay

theorem query_some (s t : State) (b : Bool) (w : Symbol)
    (h : advance s b=some t) :
    machine.transition (stateNum s) (some b) w (markers (count s) (head s))=
      .step (stateNum t) (writeSymbol s b) .right .stay (motion s b) := by
  cases s <;> cases b <;>
    try (simp [advance] at h; subst t; rfl)
  all_goals
    rename_i n
    cases n <;> simp [advance] at h
    all_goals subst t <;> simp [machine,stateNum,head,count,markers,writeSymbol,motion] <;> omega

theorem query_none (s : State) (b : Bool) (w : Symbol)
    (h : advance s b=none) :
    machine.transition (stateNum s) (some b) w (markers (count s) (head s))=.halt false := by
  cases s <;> cases b <;> simp [advance] at h
  all_goals
    rename_i n
    cases n <;> simp at h
    all_goals simp [machine,stateNum,head,count,markers] <;> omega

theorem query_end (s : State) (w : Symbol) :
    machine.transition (stateNum s) none w (markers (count s) (head s))=.halt (finish s) := by
  cases s <;> rfl

theorem config_step (s t : State) (b : Bool) (i : Int) (h : advance s b=some t) :
    (config s i).advance (stateNum t) (writeSymbol s b) .right .stay (motion s b)=config t (i+1) := by
  cases s with
  | fresh | inside | sign =>
    cases b <;> simp [advance] at h <;> subst t <;>
      simp [config,Config.advance,head,count,writeSymbol,motion,Move.apply,marker_zero]
  | forward n =>
    cases b
    · simp [advance] at h
      subst t
      simp [config,Config.advance,head,count,writeSymbol,motion,Move.apply]
      exact blank_write n n (marker_right n)
    · simp [advance] at h
      subst t
      simp [config,Config.advance,head,count,writeSymbol,motion,Move.apply]
      exact write_next n
  | backward n =>
    cases b <;> cases n <;> simp [advance] at h
    · subst t
      simp [config,Config.advance,head,count,writeSymbol,motion,Move.apply,marker_zero]
    · subst t
      simp [config,Config.advance,head,count,writeSymbol,motion,Move.apply]
      rename_i n
      simpa using clear_last n

theorem scan_run (x w xs : Bits) (s : State) (i : Int) (extra : Nat)
    (rd : Reads (load x) i xs) :
    machine.run x w (xs.length+1+extra) (config s i)=some (scan s xs) := by
  induction xs generalizing s i with
  | nil =>
    have h : load x i=none := rd.head
    rw [show ([] : Bits).length+1+extra=extra+1 by simp [Nat.add_comm],Machine.run.eq_2]
    have st : (config s i).state=stateNum s := rfl
    have ip : (config s i).input=i := rfl
    have cp : (config s i).cert=0 := rfl
    have cell : (config s i).work (config s i).head=markers (count s) (head s) := rfl
    rw [st,ip,cp,cell]
    rw [h,query_end]
    rfl
  | cons b xs ih =>
    have rd0 : load x i=some b := rd.head
    rw [show (b::xs).length+1+extra=(xs.length+1+extra)+1 by simp; omega,Machine.run.eq_2]
    have st : (config s i).state=stateNum s := rfl
    have ip : (config s i).input=i := rfl
    have cp : (config s i).cert=0 := rfl
    have cell : (config s i).work (config s i).head=markers (count s) (head s) := rfl
    rw [st,ip,cp,cell]
    rw [rd0]
    cases e : advance s b with
    | none => rw [query_none s b _ e]; simp [scan,e]
    | some t =>
      rw [query_some s t b _ e]
      change machine.run x w _ ((config s i).advance _ _ _ _ _)=_
      rw [config_step s t b i e]
      exact (ih t (i+1) rd.tail).trans (by simp [scan,e])

theorem machine_eval (x w : Bits) :
    machine.eval x w (x.length+1)=some ((Decode.decodeFormula x).isSome) := by
  have e : ({state := machine.start} : Config machine.q)=config .fresh 0 := by
    simp [config,stateNum,head,count,machine,marker_zero]
  unfold Machine.eval
  rw [e,←scan_decode]
  exact scan_run x w x .fresh 0 0 (reads_load x)

end PvsNP.CNF.Syntax
