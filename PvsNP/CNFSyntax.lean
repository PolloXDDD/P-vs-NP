import PvsNP.CNFDecode

/-! A one-pass syntax scanner. An abstract counter counts the
unary return path; the next module realizes it on a real tape. -/
set_option autoImplicit false
namespace PvsNP.CNF.Syntax
open Decode

inductive State where
  | fresh | inside | sign | forward (n : Nat) | backward (n : Nat)
  deriving DecidableEq, Repr

def advance : State → Bool → Option State
  | .fresh,b | .inside,b => some (if b then .sign else .fresh)
  | .sign,_ => some (.forward 0)
  | .forward n,true => some (.forward (n+1))
  | .forward n,false => some (.backward n)
  | .backward (n+1),true => some (.backward n)
  | .backward 0,false => some .inside
  | .backward _,_ => none

def finish (s : State) : Bool := s==.fresh

def scan (s : State) : Bits → Bool
  | [] => finish s
  | b::xs => match advance s b with
    | none => false
    | some t => scan t xs

theorem scan_back (n : Nat) (xs : Bits) :
    scan (.backward n) xs=
      match readUnary xs with
      | none => false
      | some (k,r) => if n=k then scan .inside r else false := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons b xs ih =>
    cases b with
    | false =>
      cases n <;> rfl
    | true =>
      cases n with
      | zero =>
        simp only [scan,advance,readUnary]
        cases e : readUnary xs with
        | none => rfl
        | some p => obtain ⟨k,r⟩ := p; simp
      | succ n =>
        simp only [scan,advance,readUnary]
        rw [ih]
        cases e : readUnary xs with
        | none => rfl
        | some p => obtain ⟨k,r⟩ := p; simp

theorem scan_forward (n : Nat) (xs : Bits) :
    scan (.forward n) xs=
      match readUnary xs with
      | none => false
      | some (k,r) => scan (.backward (n+k)) r := by
  induction xs generalizing n with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [scan,advance,readUnary]
    | true =>
      simp only [scan,advance,readUnary]
      rw [ih]
      cases e : readUnary xs with
      | none => rfl
      | some p =>
        obtain ⟨k,r⟩ := p
        simp [Nat.add_comm,Nat.add_left_comm]

theorem scan_sign (xs : Bits) :
    scan .sign xs=match readLiteral xs with
      | none => false
      | some (_,r) => scan .inside r := by
  cases xs with
  | nil => rfl
  | cons s xs =>
    simp only [scan,advance,scan_forward,readLiteral,Nat.zero_add]
    cases e : readUnary xs with
    | none => rfl
    | some p =>
      obtain ⟨n,r⟩ := p
      simp only [scan_back]
      cases e2 : readUnary r with
      | none => simp [e2]
      | some p =>
        obtain ⟨k,t⟩ := p
        by_cases h : n=k <;> simp [e2,h]

def boundary (rev : Clause) : State := if rev=[] then .fresh else .inside

theorem parse_scan (k : Nat) (xs : Bits) (rev : Clause) (h : xs.length<k) :
    scan (boundary rev) xs=(parseLoop k xs rev).isSome := by
  induction k generalizing xs rev with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil =>
      by_cases e : rev=[] <;> simp [scan,boundary,finish,parseLoop,e]
    | cons b xs =>
      have hk : xs.length<k := by simp at h; omega
      cases b with
      | false =>
        have e : scan (boundary rev) (false::xs)=scan .fresh xs := by
          unfold boundary
          split <;> rfl
        rw [e,parseLoop]
        have r := ih xs [] hk
        change scan .fresh xs=_ at r
        rw [r]
        cases parseLoop k xs [] <;> rfl
      | true =>
        have e : scan (boundary rev) (true::xs)=scan .sign xs := by
          unfold boundary
          split <;> rfl
        rw [e,scan_sign,parseLoop]
        cases er : readLiteral xs with
        | none => rfl
        | some p =>
          obtain ⟨l,rest⟩ := p
          have len := congrArg List.length (literal_shape er)
          simp only [List.length_cons,List.length_append,literal_length] at len
          have small : rest.length<k := by omega
          exact ih rest (l::rev) small

theorem scan_decode (x : Bits) : scan .fresh x=(decodeFormula x).isSome :=
  parse_scan (x.length+1) x [] (by omega)

end PvsNP.CNF.Syntax
