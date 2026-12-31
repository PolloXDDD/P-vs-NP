import PvsNP.ResolutionMask
import PvsNP.Printer.WordAccess

/-! Packed fixed-width rows: two bits per variable, positive then
negative presence. The checker can now be expressed in actual
word-register operations, with no list-valued cell or arithmetic
oracle. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Mask
open Printer

def rowBits : Row → Bits
  | [] => []
  | (p,n)::rs => p::n::rowBits rs

def dbBits : DB → Bits
  | [] => []
  | r::rs => rowBits r++dbBits rs

def Rect (n : Nat) (db : DB) : Prop := ∀ r∈db,r.length=n

def signOffset (b : Bool) : Nat := if b then 0 else 1

theorem row_bits_length (r : Row) : (rowBits r).length=2*r.length := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨a,b⟩ := p
    simp [rowBits,ih,Nat.mul_succ]

theorem db_bits_length {n : Nat} {db : DB} (fit : Rect n db) :
    (dbBits db).length=2*n*db.length := by
  induction db with
  | nil => rfl
  | cons r rs ih =>
    have h := fit r (by simp)
    rw [dbBits,List.length_append,row_bits_length,h,ih (fun t ht => fit t (by simp [ht])),
      List.length_cons,Nat.mul_succ]
    omega

theorem row_bit_lookup (r : Row) (i : Nat) (b : Bool) (hi : i<r.length) :
    (rowBits r)[2*i+signOffset b]?=some (hasBit r i b) := by
  induction r generalizing i with
  | nil => simp at hi
  | cons p rs ih =>
    obtain ⟨v,w⟩ := p
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      have h : i<rs.length := by simp at hi; omega
      have e : 2*(i+1)+signOffset b=(2*i+signOffset b)+1+1 := by omega
      rw [e]
      change (rowBits rs)[2*i+signOffset b]?=some (hasBit ((v,w)::rs) (i+1) b)
      exact ih i h

theorem db_bit_lookup {n : Nat} {db : DB} (fit : Rect n db)
    (j i : Nat) (b : Bool) (hj : j<db.length) (hi : i<n) :
    (dbBits db)[2*(n*j+i)+signOffset b]?=some (hasBit db[j] i b) := by
  induction db generalizing j with
  | nil => simp at hj
  | cons r rs ih =>
    have len := fit r (by simp)
    cases j with
    | zero =>
      have h : i<r.length := len.symm ▸ hi
      have lt : 2*i+signOffset b<(rowBits r).length := by
        rw [row_bits_length,len]
        cases b <;> simp [signOffset] <;> omega
      change (rowBits r++dbBits rs)[2*(n*0+i)+signOffset b]?=_
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left lt]
      exact row_bit_lookup r i b h
    | succ j =>
      have h : j<rs.length := by simp at hj; omega
      have off : 2*(n*(j+1)+i)+signOffset b=2*n+(2*(n*j+i)+signOffset b) := by
        simp [Nat.mul_succ,Nat.mul_add]; omega
      change (rowBits r++dbBits rs)[2*(n*(j+1)+i)+signOffset b]?=_
      rw [off,List.getElem?_append_right (by rw [row_bits_length,len]; omega),
        row_bits_length,len,Nat.add_sub_cancel_left]
      exact ih (fun t ht => fit t (by simp [ht])) j h

def bit (width : Nat) (db : Bits) (j i : Nat) (b : Bool) : Bool :=
  db[2*(width*j+i)+signOffset b]?.getD false

def flatValid (width rows : Nat) (db : Bits) (s : Step) : Bool :=
  s.pos<rows && s.neg<rows && s.pivot<width &&
    bit width db s.pos s.pivot true && !bit width db s.pos s.pivot false &&
    bit width db s.neg s.pivot false && !bit width db s.neg s.pivot true

def flatResolved (width : Nat) (db : Bits) (s : Step) : Bits :=
  (List.finRange width).flatMap fun i =>
    [if i.val=s.pivot then false else bit width db s.pos i.val true || bit width db s.neg i.val true,
     if i.val=s.pivot then false else bit width db s.pos i.val false || bit width db s.neg i.val false]

def encodeResult (r : Option DB) : Bits :=
  match r with
  | none => [false]
  | some db => true::dbBits db

def flatStep (width rows : Nat) (db : Bits) (s : Step) : Bits :=
  if flatValid width rows db s then true::(db++flatResolved width db s) else [false]

theorem db_bits_append (a b : DB) : dbBits (a++b)=dbBits a++dbBits b := by
  induction a with
  | nil => rfl
  | cons r rs ih => simp [dbBits,ih,List.append_assoc]

theorem row_bits_map (xs : List Nat) (f : Nat → Bool × Bool) :
    rowBits (xs.map f)=xs.flatMap (fun i => [(f i).1,(f i).2]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases e : f i
    simp [rowBits,e,ih]

theorem flat_resolved_exact {width : Nat} {db : DB} (fit : Rect width db) (s : Step)
    (hp : s.pos<db.length) (hn : s.neg<db.length) :
    flatResolved width (dbBits db) s=rowBits (rowResolve width s.pivot db[s.pos] db[s.neg]) := by
  unfold flatResolved rowResolve
  rw [row_bits_map]
  have eq : List.range width=(List.finRange width).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [eq,List.flatMap_map]
  congr 1
  funext i
  have lt := i.isLt
  unfold bit
  rw [db_bit_lookup fit s.pos i.val true hp lt,db_bit_lookup fit s.neg i.val true hn lt,
    db_bit_lookup fit s.pos i.val false hp lt,db_bit_lookup fit s.neg i.val false hn lt]
  simp only [Option.getD_some,hasBit,ite_true,Bool.false_eq_true,ite_false]
  by_cases e : i.val=s.pivot <;> simp [e,join]

theorem flat_valid_exact {width : Nat} {db : DB} (fit : Rect width db) (s : Step)
    (hp : s.pos<db.length) (hn : s.neg<db.length) :
    flatValid width db.length (dbBits db) s=validRow s.pivot db[s.pos] db[s.neg] := by
  by_cases h : s.pivot<width
  · unfold flatValid bit
    rw [db_bit_lookup fit s.pos s.pivot true hp h,db_bit_lookup fit s.pos s.pivot false hp h,
      db_bit_lookup fit s.neg s.pivot false hn h,db_bit_lookup fit s.neg s.pivot true hn h]
    simp [hp,hn,h,validRow]
  · have e : entry db[s.pos] s.pivot=(false,false) := by
      unfold entry
      rw [List.getElem?_eq_none (by rw [fit _ (List.getElem_mem hp)]; omega)]
      rfl
    simp [flatValid,h,validRow,hasBit,e]

theorem flat_step_exact {width : Nat} {db : DB} (fit : Rect width db) (s : Step) :
    flatStep width db.length (dbBits db) s=encodeResult (step width db s) := by
  by_cases hp : s.pos<db.length
  · by_cases hn : s.neg<db.length
    · unfold flatStep step
      simp only [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hn]
      rw [flat_valid_exact fit s hp hn]
      by_cases v : validRow s.pivot db[s.pos] db[s.neg]
      · simp [v,encodeResult,db_bits_append,dbBits,flat_resolved_exact fit s hp hn]
      · simp [v,encodeResult]
    · simp [flatStep,flatValid,hn,step,List.getElem?_eq_getElem hp,encodeResult]
  · simp [flatStep,flatValid,hp,step,encodeResult]

end PvsNP.CNF.ResolutionProof.Mask
