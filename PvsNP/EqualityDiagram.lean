import PvsNP.DecisionDiagram
import PvsNP.LocalObstruction

/-! The same equality relation has exponential width in a block
ordering but constant width when pairs of bits are read consecutively.
The lower bound concerns exact ordered diagrams, not general SAT. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram
open ParityProjection (words words_length words_nodup word_length)

def blockEquality (n : Nat) (bs : Bits) : Bool :=
  decide (bs.take n=bs.drop n)

theorem block_value {n : Nat} (a b : Bits) (ha : a.length=n) :
    blockEquality n (a++b)=decide (a=b) := by
  subst n
  simp [blockEquality]

theorem block_separates (n : Nat) :
    SeparatesAt (blockEquality n) (words n) n := by
  intro a ha b hb ne
  refine ⟨a,word_length ha,?_⟩
  rw [block_value a a (word_length ha),block_value b a (word_length hb)]
  simp [Ne.symm ne]

theorem block_width {n w : Nat} (d : Diagram w)
    (correct : ∀ a b : Bits, a.length=n → b.length=n →
      eval d (a++b)=decide (a=b)) : 2^n≤w := by
  have lower := fixed_width (d := d) (k := n) (m := n)
    (words_nodup n) (fun _ h => word_length h) (block_separates n)
    (fun a ha b hb => (correct a b (word_length ha) hb).trans
      (block_value a b (word_length ha)).symm)
  simpa [words_length] using lower

def interleave : Bits → Bits → Bits
  | a::as,b::bs => a::b::interleave as bs
  | _,_ => []

theorem interleave_length {a b : Bits} (h : a.length=b.length) :
    (interleave a b).length=2*a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp [interleave,ih h]
      omega

/-- At an even position, 0/1 stores the current first bit; at
    an odd position, compare the second bit and return to 0 on
    agreement. State 2 is a permanent mismatch. -/
def pairNext (i : Nat) (s : Fin 3) (b : Bool) : Fin 3 :=
  if s.val=2 then 2
  else if i%2=0 then (if b then 1 else 0)
  else if (s.val=1) ↔ b=true then 0 else 2

def pairDiagram : Diagram 3 :=
  ⟨0,pairNext,fun s => s.val==0⟩

theorem pair_sink (i : Nat) (bs : Bits) :
    run pairDiagram i 2 bs=2 := by
  induction bs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    change run pairDiagram (i+1) (pairNext i 2 x) xs=2
    have e : pairNext i 2 x=2 := by simp [pairNext]
    rw [e,ih]

theorem pair_pass (i : Nat) (b : Bool) (s : Bits) :
    run pairDiagram (2*i) 0 (b::b::s)=
      run pairDiagram (2*(i+1)) 0 s := by
  have even : (2*i)%2=0 := by omega
  have eq : 2*i+1+1=2*(i+1) := by omega
  cases b <;>
    simp [run,pairDiagram,pairNext,even,eq]

theorem pair_fail (i : Nat) (x y : Bool) (h : x≠y) (s : Bits) :
    run pairDiagram (2*i) 0 (x::y::s)=2 := by
  have even : (2*i)%2=0 := by omega
  cases x <;> cases y <;> simp [run,pairDiagram,pairNext,even] at h ⊢
  · exact pair_sink _ _
  · exact pair_sink _ _

theorem interleaved_state (i : Nat) (a b : Bits) (len : a.length=b.length) :
    run pairDiagram (2*i) 0 (interleave a b)=if a=b then 0 else 2 := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have l : xs.length=ys.length := by simpa using len
      by_cases e : x=y
      · subst y
        rw [interleave,pair_pass,ih (i+1) ys l]
        simp
      · rw [interleave,pair_fail i x y e]
        simp [e]

theorem interleaved_exact (a b : Bits) (len : a.length=b.length) :
    eval pairDiagram (interleave a b)=decide (a=b) := by
  unfold eval
  change pairDiagram.accept (run pairDiagram (2*0) 0 (interleave a b))=_
  rw [interleaved_state 0 a b len]
  by_cases eq : a=b <;> simp [eq,pairDiagram]

/-- A width-two diagram computes parity for every word. This directly
    avoids the exponential ordinary-CNF projection proved earlier. -/
def parityNext (s : Fin 2) (b : Bool) : Fin 2 :=
  if Bool.xor (s.val==1) b then 1 else 0

def parityDiagram : Diagram 2 :=
  ⟨0,fun _ => parityNext,fun s => s.val==0⟩

theorem parity_state (i : Nat) (s : Fin 2) (bs : Bits) :
    ((run parityDiagram i s bs).val==1)=
      Bool.xor (s.val==1) (ParityProjection.parity bs) := by
  induction bs generalizing i s with
  | nil => simp [run,ParityProjection.parity]
  | cons b bs ih =>
    simp only [run,ParityProjection.parity,ih]
    change Bool.xor ((parityNext s b).val==1) (ParityProjection.parity bs)=_
    unfold parityNext
    cases e : (s.val==1) <;> cases b <;> cases p : ParityProjection.parity bs <;> decide

theorem parityDiagram_exact (bs : Bits) :
    eval parityDiagram bs= !(ParityProjection.parity bs) := by
  have h := parity_state 0 0 bs
  change ((run parityDiagram 0 0 bs).val==1)=Bool.xor false (ParityProjection.parity bs) at h
  simp only [Bool.false_xor] at h
  unfold eval
  change ((run parityDiagram 0 0 bs).val==0)=_
  let s := run parityDiagram 0 0 bs
  have b := s.isLt
  have two : s.val=0 ∨ s.val=1 := by omega
  change (s.val==1)=_ at h
  change (s.val==0)=_
  rcases two with z | o
  · simp [z] at h ⊢
    exact h
  · simp [o] at h ⊢
    exact h

end PvsNP.CNF.DecisionDiagram
