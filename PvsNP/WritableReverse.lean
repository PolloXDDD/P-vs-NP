import PvsNP.WritableMachine

/-! Reverse embedding: the original two read-only words live on
writable tapes zero and one, but their cells are always rewritten
unchanged. Tape two is the original work tape. One source query is
one target query, for every clock and every input/certificate. -/
set_option autoImplicit false
namespace PvsNP
namespace Machine

def toWritable (m : Machine) : WritableMachine Symbol 3 where
  q := m.q
  start := m.start
  blank := none
  bit := some
  inputTape := 0
  certTape := 1
  distinct := by decide
  transition s rs :=
    match m.transition s (rs 0) (rs 1) (rs 2) with
    | .halt b => .halt b
    | .step u b i j d => .step u (fun h => if h=2 then b else rs h)
        (fun h => if h=0 then i else if h=1 then j else d)

def writableImage {q : Nat} (x w : Bits) (c : Config q) : AlphabetConfig Symbol q 3 :=
  ⟨c.state,0,0,fun h => if h=0 then c.input else if h=1 then c.cert else c.head,
    fun h => if h=0 then load x else if h=1 then load w else c.work⟩

theorem image_read_zero {q : Nat} (x w : Bits) (c : Config q) :
    (writableImage x w c).read 0=load x c.input := rfl

theorem image_read_one {q : Nat} (x w : Bits) (c : Config q) :
    (writableImage x w c).read 1=load w c.cert := rfl

theorem image_read_two {q : Nat} (x w : Bits) (c : Config q) :
    (writableImage x w c).read 2=c.work c.head := rfl

theorem fin_three (h : Fin 3) : h=0 ∨ h=1 ∨ h=2 := by
  have e : h.val=0 ∨ h.val=1 ∨ h.val=2 := by omega
  rcases e with e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Fin.ext e))

theorem writable_advance {q : Nat} (x w : Bits) (c : Config q) (s : Fin q)
    (b : Symbol) (i j d : Move) :
    (writableImage x w c).advance s (fun h => if h=2 then b else (writableImage x w c).read h)
      .stay .stay (fun h => if h=0 then i else if h=1 then j else d)=
      writableImage x w (c.advance s b i j d) := by
  unfold AlphabetConfig.advance writableImage
  congr 1
  · funext h
    rcases fin_three h with e|e|e <;> subst h <;> rfl
  · funext h z
    rcases fin_three h with e|e|e
    · subst h
      simp only [show (0:Fin 3)≠2 by decide,ite_false,ite_true,AlphabetConfig.read,Config.advance]
      split <;> simp_all
    · subst h
      simp only [show (1:Fin 3)≠2 by decide,show (1:Fin 3)≠0 by decide,ite_false,ite_true,AlphabetConfig.read,Config.advance]
      split <;> simp_all
    · subst h
      rfl

theorem writable_run (m : Machine) (x w : Bits) (n : Nat) (c : Config m.q) :
    m.toWritable.core.run [] [] n (writableImage x w c)=m.run x w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [AlphabetMachine.run,Machine.run,WritableMachine.core,toWritable,
      image_read_zero,image_read_one,image_read_two]
    have hs : (writableImage x w c).state=c.state := rfl
    rw [hs]
    cases m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt => rfl
    | step s b i j d =>
      change m.toWritable.core.run [] [] n
        ((writableImage x w c).advance s _ .stay .stay _)=_
      rw [writable_advance]
      exact ih _

theorem writable_init (m : Machine) (x w : Bits) :
    m.toWritable.init x w=writableImage x w {state := m.start} := by
  unfold WritableMachine.init writableImage
  congr 1
  · funext h
    rcases fin_three h with e|e|e <;> subst h <;> rfl
  · funext h z
    rcases fin_three h with e|e|e
    · subst h
      change m.toWritable.embed (load x z)=load x z
      cases load x z <;> rfl
    · subst h
      change m.toWritable.embed (load w z)=load w z
      cases load w z <;> rfl
    · subst h
      rfl

theorem writable_eval (m : Machine) (x w : Bits) (n : Nat) :
    m.toWritable.eval x w n=m.eval x w n := by
  unfold WritableMachine.eval Machine.eval
  rw [writable_init]
  exact writable_run m x w n _

end Machine
end PvsNP
