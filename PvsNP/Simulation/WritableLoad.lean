import PvsNP.WritableMachine
import PvsNP.Simulation.ReadTwo.Preload

/-! Charged conversion of conventional preloaded tapes into the
blank-work-tape machine. Each selected encoded right stack is filled
by the verified preloader; a final query puts cell zero into control
and drops that cell from the right stacks. -/
set_option autoImplicit false
namespace PvsNP.Simulation.WritableLoad
open Stacks (Store Row Plan Op row update zero empty)
open AlphabetTracks
open ReadTwo (stayInput stay_input)
open ReadTwo.Preload
open ReadTwo.Stacks (Program)
open Stacks.Virtual (sides)
variable {A R : Type} {r : Nat}

def sel (j : Fin r) (i : TrackIndex r R) : Bool := i.1.1 == j && i.2

def enc (m : WritableMachine A r) (codec : Codec A R m.blank)
    (i : TrackIndex r R) (b : Bool) : Symbol := codec.encode (m.bit b) i.1.2

def raw (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits) :
    Store (TrackIndex r R) :=
  suffix (sel m.certTape) (enc m codec) w 0
    (suffix (sel m.inputTape) (enc m codec) x 0 (zero _))

theorem disjoint (m : WritableMachine A r) (codec : Codec A R m.blank) (x : Bits)
    (i : TrackIndex r R) (h : sel m.certTape i=true) :
    suffix (sel m.inputTape) (enc m codec) x 0 (zero _) i=empty := by
  have e : i.1.1=m.certTape := by
    simp [sel] at h
    exact h.1
  have hn : i.1.1≠m.inputTape := by rw [e]; exact Ne.symm m.distinct
  funext n
  simp [suffix,sel,hn,zero]

theorem raw_value (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits)
    (j : Fin r) (t : R) (side : Bool) (n : Nat) :
    raw m codec x w ((j,t),side) n=
      if side then codec.encode ((m.init x w).work j n) t else none := by
  have hzero : codec.encode m.blank t=none := codec.blank_code t
  have e (y : Bits) : (y[n]?).bind (fun b => codec.encode (m.bit b) t)=
      codec.encode (m.embed (load y n)) t := by
    rw [Stacks.word_load]
    unfold Stacks.word
    cases y[n]? <;> simp [WritableMachine.embed,hzero]
  cases side
  · simp [raw,suffix,sel,zero,empty]
  · by_cases hx : j=m.inputTape
    · simp [raw,suffix,sel,enc,WritableMachine.init,hx,m.distinct,e]
    · by_cases hw : j=m.certTape
      · simp [raw,suffix,sel,enc,WritableMachine.init,hw,Ne.symm m.distinct,e]
      · simp [raw,suffix,sel,WritableMachine.init,hx,hw,zero,empty,hzero]

def dropHeads : Plan (TrackIndex r R) :=
  fun i => if i.2 then .drop i else .copy i

def initialControl (m : WritableMachine A r) (codec : Codec A R m.blank)
    (tops : Row (TrackIndex r R)) : Control A m.q r :=
  (m.start,fun j => codec.decode fun t => tops ((j,t),true))

theorem initial_control (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits) :
    initialControl m codec (row (raw m codec x w) 0)=control (m.init x w) := by
  apply Prod.ext
  · rfl
  · funext j
    change codec.decode (fun t => raw m codec x w ((j,t),true) 0)=_
    have e : (fun t => raw m codec x w ((j,t),true) 0)=codec.encode ((m.init x w).read j) := by
      funext t
      rw [raw_value]
      rfl
    rw [e,codec.inverse]
    rfl

theorem initial_store (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits) :
    update dropHeads (raw m codec x w)=store codec (m.init x w) := by
  funext i n
  obtain ⟨⟨j,t⟩,side⟩ := i
  cases side
  · simp only [update,dropHeads,Bool.false_eq_true,ite_false,Op.eval,raw_value]
    change none=codec.encode ((m.init x w).work j (0-1-(n:Int))) t
    have e (y : Bits) : load y (0-1-(n:Int))=none := by
      unfold load
      rw [ite_eq_left (by omega)]
    simp only [WritableMachine.init,e,WritableMachine.embed]
    split
    · exact (codec.blank_code t).symm
    · split <;> exact (codec.blank_code t).symm
  · simp only [update,dropHeads,ite_true,Op.eval,Cells.pop,raw_value]
    change codec.encode ((m.init x w).work j ((n+1:Nat):Int)) t=
      codec.encode ((m.init x w).work j (0+1+(n:Int))) t
    rw [show ((n+1:Nat):Int)=0+1+(n:Int) by omega]

def finish (m : WritableMachine A r) (codec : Codec A R m.blank) :
    Program (Unit ⊕ Control A m.q r) (TrackIndex r R) where
  start := .inl ()
  table q a tops :=
    match q with
    | .inl _ => .inr (.inr (initialControl m codec tops),stayInput,dropHeads)
    | .inr u => ((AlphabetTracks.program m.core codec).table u a tops).map id
        (fun (v,d,p) => (.inr v,d,p))

theorem finish_run (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits)
    (n : Nat) (q : Control A m.q r) (i : ReadTwo.InputPos) (s : Store (TrackIndex r R)) :
    (finish m codec).run x w n (.inr q) i s =
      (AlphabetTracks.program m.core codec).run x w n q i s := by
  induction n generalizing q i s with
  | zero => rfl
  | succ n ih =>
    simp only [Program.run]
    simp only [finish]
    cases (AlphabetTracks.program m.core codec).table q (ReadTwo.readInput x w i) (row s 0) with
    | inl b => rfl
    | inr t =>
      obtain ⟨v,d,p⟩ := t
      exact ih v (ReadTwo.moveInput d i) (update p s)

theorem finish_init (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits) (n : Nat) :
    (finish m codec).run x w (n+1) (.inl ()) (0,0) (raw m codec x w)=m.eval x w n := by
  rw [Program.run]
  simp only [finish,stay_input]
  change (finish m codec).run x w n (.inr (initialControl m codec (row (raw m codec x w) 0)))
    (0,0) (update dropHeads (raw m codec x w))=_
  rw [finish_run,initial_control,initial_store]
  exact (program_run m.core codec x w n (m.init x w)).trans (m.run_blind x w n (m.init x w))

def program (m : WritableMachine A r) (codec : Codec A R m.blank) :
    Program (Bool ⊕ Bool ⊕ Unit ⊕ Control A m.q r) (TrackIndex r R) :=
  prepend (prepend (finish m codec) true (sel m.certTape) (enc m codec))
    false (sel m.inputTape) (enc m codec)

/-- Includes both complete scans, both rewinds, both blank-boundary
queries and the final current-symbol transfer. -/
def budget (x w : Bits) (n : Nat) : Nat := 2*(x.length+w.length)+5+n

theorem program_eval (m : WritableMachine A r) (codec : Codec A R m.blank) (x w : Bits) (n : Nat) :
    (program m codec).eval x w (budget x w n)=m.eval x w n := by
  unfold Program.eval program budget
  rw [show 2*(x.length+w.length)+5+n=2*x.length+2+(2*w.length+2+(n+1)) by omega]
  have h := load_run (prepend (finish m codec) true (sel m.certTape) (enc m codec))
    false (sel m.inputTape) (enc m codec) x w (zero _) 0 (2*w.length+2+(n+1)) (fun _ _ => rfl)
  simp only [active,pos,Bool.false_eq_true,ite_false] at h
  refine h.trans ?_
  have h2 := load_run (finish m codec) true (sel m.certTape) (enc m codec)
    x w (suffix (sel m.inputTape) (enc m codec) x 0 (zero _)) 0 (n+1) (disjoint m codec x)
  simp only [active,pos,ite_true] at h2
  exact h2.trans (finish_init m codec x w n)

theorem realize_with_codec [Listed A] [Listed R] (m : WritableMachine A r)
    (codec : Codec A R m.blank) : ∃ (t : Machine) (k : Nat),0<k ∧ ∀ x w n,
      t.eval x w (k*(budget x w n*(2*budget x w n+2)))=m.eval x w n := by
  obtain ⟨t,k,hk,e⟩ := (program m codec).realize
  exact ⟨t,k,hk,fun x w n => (e x w _).trans (program_eval m codec x w n)⟩

theorem realize [Listed A] (m : WritableMachine A r) :
    ∃ (t : Machine) (k : Nat),0<k ∧ ∀ x w n,
      t.eval x w (k*(budget x w n*(2*budget x w n+2)))=m.eval x w n :=
  realize_with_codec m (finiteCodec m.blank)

end PvsNP.Simulation.WritableLoad
