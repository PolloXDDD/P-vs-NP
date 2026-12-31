import PvsNP.Simulation.AlphabetCodec

/-! Each source symbol is encoded across a fixed finite set of
tracks. Every track uses the same head movement as its source
work tape. The read-only input and certificate remain physical
read-only heads; none is packed into a hidden oracle. -/
set_option autoImplicit false
namespace PvsNP.Simulation.AlphabetTracks
open Stacks
open Stacks.Virtual (sides write next slide next_ok slide_ok)
open ReadTwo (readInput)
variable {A R : Type} {r q : Nat} {blank : A}

abbrev TrackIndex (r : Nat) (R : Type) := (Fin r × R) × Bool
abbrev Control (A : Type) (q r : Nat) := Fin q × (Fin r → A)

def liftTrack (j : Fin r) (t : R) : Op Bool → Op (TrackIndex r R)
  | .clear => .clear
  | .copy side => .copy ((j,t),side)
  | .cons b side => .cons b ((j,t),side)
  | .drop side => .drop ((j,t),side)

theorem lift_track_eval (j : Fin r) (t : R) (o : Op Bool) (s : Store (TrackIndex r R)) :
    (liftTrack j t o).eval s=o.eval (fun side => s ((j,t),side)) := by
  cases o <;> rfl

def encodedTape (c : AlphabetConfig A q r) (codec : Codec A R blank) (j : Fin r) (t : R) : Tape :=
  fun z => codec.encode (c.work j z) t

def store (codec : Codec A R blank) (c : AlphabetConfig A q r) : Store (TrackIndex r R) :=
  fun i => sides (encodedTape c codec i.1.1 i.1.2) (c.head i.1.1) i.2

def control (c : AlphabetConfig A q r) : Control A q r := (c.state,c.read)

def plan (codec : Codec A R blank) (b : Fin r → A) (d : Fin r → Move) :
    Plan (TrackIndex r R) :=
  fun i => liftTrack i.1.1 i.1.2 (slide (d i.1.1) (codec.encode (b i.1.1) i.1.2) i.2)

def nextControl (codec : Codec A R blank) (s : Fin q) (b : Fin r → A) (d : Fin r → Move)
    (tops : Row (TrackIndex r R)) : Control A q r :=
  (s,fun j => codec.decode fun t => next (d j) (codec.encode (b j) t) (fun side => tops ((j,t),side)))

theorem encoded_advance (codec : Codec A R blank) (c : AlphabetConfig A q r)
    (s : Fin q) (b : Fin r → A) (i j : Move) (d : Fin r → Move) (h : Fin r) (t : R) :
    write (encodedTape c codec h t) (c.head h) (codec.encode (b h) t)=
      encodedTape (c.advance s b i j d) codec h t := by
  funext z
  simp only [write,encodedTape,AlphabetConfig.advance]
  split <;> rfl

theorem control_advance (codec : Codec A R blank) (c : AlphabetConfig A q r)
    (s : Fin q) (b : Fin r → A) (i j : Move) (d : Fin r → Move) :
    nextControl codec s b d (row (store codec c) 0)=control (c.advance s b i j d) := by
  apply Prod.ext
  · rfl
  · funext h
    change codec.decode (fun t => next (d h) (codec.encode (b h) t)
      (fun side => sides (encodedTape c codec h t) (c.head h) side 0))=
      (c.advance s b i j d).read h
    have e : (fun t => next (d h) (codec.encode (b h) t)
        (fun side => sides (encodedTape c codec h t) (c.head h) side 0))=
        codec.encode ((c.advance s b i j d).read h) := by
      funext t
      rw [show next (d h) (codec.encode (b h) t)
        (fun side => sides (encodedTape c codec h t) (c.head h) side 0)=
        write (encodedTape c codec h t) (c.head h) (codec.encode (b h) t) ((d h).apply (c.head h))
        from next_ok _ _ _ _]
      rw [encoded_advance codec c s b i j d h t]
      rfl
    rw [e,codec.inverse]

theorem store_advance (codec : Codec A R blank) (c : AlphabetConfig A q r)
    (s : Fin q) (b : Fin r → A) (i j : Move) (d : Fin r → Move) :
    update (plan codec b d) (store codec c)=store codec (c.advance s b i j d) := by
  funext h
  obtain ⟨⟨t,jt⟩,side⟩ := h
  change (liftTrack t jt (slide (d t) (codec.encode (b t) jt) side)).eval (store codec c)=_
  rw [lift_track_eval]
  have e := congrFun (slide_ok (encodedTape c codec t jt) (c.head t) (codec.encode (b t) jt) (d t)) side
  rw [encoded_advance codec c s b i j d t jt] at e
  exact e

def program (m : AlphabetMachine A r) (codec : Codec A R m.blank) :
    ReadTwo.Stacks.Program (Control A m.q r) (TrackIndex r R) where
  start := (m.start,fun _ => m.blank)
  table qa x tops :=
    match m.transition qa.1 x.1 x.2 qa.2 with
    | .halt b => .inl b
    | .step s b i j d => .inr (nextControl codec s b d tops,(i,j),plan codec b d)

theorem program_run (m : AlphabetMachine A r) (codec : Codec A R m.blank) (x w : Bits)
    (n : Nat) (c : AlphabetConfig A m.q r) :
    (program m codec).run x w n (control c) (c.input,c.cert) (store codec c)=m.run x w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ReadTwo.Stacks.Program.run,AlphabetMachine.run]
    simp only [program,control,readInput]
    cases e : m.transition c.state (load x c.input) (load w c.cert) c.read with
    | halt => rfl
    | step s b i j d =>
      change (program m codec).run x w n (nextControl codec s b d (row (store codec c) 0))
        (i.apply c.input,j.apply c.cert) (update (plan codec b d) (store codec c))=_
      rw [control_advance codec c s b i j d,store_advance codec c s b i j d]
      exact ih (c.advance s b i j d)

theorem initial_store (m : AlphabetMachine A r) (codec : Codec A R m.blank) :
    store codec m.init=zero (TrackIndex r R) := by
  funext i n
  obtain ⟨⟨t,j⟩,side⟩ := i
  cases side <;> exact codec.blank_code j

theorem program_eval (m : AlphabetMachine A r) (codec : Codec A R m.blank)
    (x w : Bits) (n : Nat) :
    (program m codec).eval x w n=m.eval x w n := by
  have e := program_run m codec x w n m.init
  rw [initial_store] at e
  exact e

theorem realize_with_codec [Listed A] [Listed R] (m : AlphabetMachine A r)
    (codec : Codec A R m.blank) :
    ∃ (t : Machine) (k : Nat),0<k ∧ ∀ (x w : Bits) (n : Nat),
      t.eval x w (k*(n*(2*n+2)))=m.eval x w n := by
  obtain ⟨t,k,hk,e⟩ := (program m codec).realize
  exact ⟨t,k,hk,fun x w n => (e x w n).trans (program_eval m codec x w n)⟩

theorem realize [Listed A] (m : AlphabetMachine A r) :
    ∃ (t : Machine) (k : Nat),0<k ∧ ∀ (x w : Bits) (n : Nat),
      t.eval x w (k*(n*(2*n+2)))=m.eval x w n :=
  realize_with_codec m (finiteCodec m.blank)

end PvsNP.Simulation.AlphabetTracks
