import PvsNP.ResolutionLocalMachine

/-! A rectangular trace certificate. The unary header gives a slot
bound q, original clause count m and resolution step count d.
The payload contains m*q literal slots of q+2 bits, a database of
m+d rows of 2*(q+1) bits, and d records of three q-bit unary fields.
All original literals (including duplicates and order) are
reconstructed and the resulting CNF code is compared to the input.
No parser or unbounded integer operations are hidden in the
machine-level checker. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open Printer (leadingOnes)
open Mask (Row DB rowBits dbBits Rect signOffset bit tails field fieldsOK)

def chunk (w : Bits) (size i : Nat) : Bits :=
  (w.drop (size*i)).take size

def firstPart (w : Bits) (size : Nat) : Bits := w.take size

structure Shape where
  q : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

def Shape.width (s : Shape) : Nat := s.q+1
def Shape.rows (s : Shape) : Nat := s.m+s.d
def Shape.slotSize (s : Shape) : Nat := s.q+2
def Shape.origSize (s : Shape) : Nat := s.slotSize*(s.q*s.m)
def Shape.dbSize (s : Shape) : Nat := 2*s.width*s.rows
def Shape.stepSize (s : Shape) : Nat := 3*s.q*s.d
def Shape.payloadSize (s : Shape) : Nat := s.origSize+s.dbSize+s.stepSize

def readShape (w : Bits) : Shape := ⟨field w 0,field w 1,field w 2⟩
def payload (w : Bits) : Bits := tails 3 w

def headerOK (w : Bits) : Bool :=
  (w[leadingOnes w]?==some false) &&
  ((tails 1 w)[leadingOnes (tails 1 w)]?==some false) &&
  ((tails 2 w)[leadingOnes (tails 2 w)]?==some false)

def literalSlot (s : Shape) (p : Bits) (j k : Nat) : Bits :=
  chunk (chunk p (s.slotSize*s.q) j) s.slotSize k

def slotActive (w : Bits) : Bool := w.head?.getD false

def slotLiteral (w : Bits) : Literal :=
  ⟨leadingOnes (w.drop 2),w[1]?.getD false⟩

def originalClause (s : Shape) (p : Bits) (j : Nat) : Clause :=
  (List.range s.q).filterMap fun k =>
    let w := literalSlot s p j k
    if slotActive w then some (slotLiteral w) else none

def original (s : Shape) (p : Bits) : Formula :=
  (List.range s.m).map (originalClause s p)

def dbWord (s : Shape) (p : Bits) : Bits := (p.drop s.origSize).take s.dbSize

def stepsWord (s : Shape) (p : Bits) : Bits := p.drop (s.origSize+s.dbSize)

def getStep (s : Shape) (p : Bits) (i : Nat) : Step :=
  let w := stepsWord s p
  let record := chunk w (3*s.q) i
  ⟨leadingOnes (chunk record s.q 0),
   leadingOnes (chunk record s.q 1),
   leadingOnes (chunk record s.q 2)⟩

def getRow (width : Nat) (db : Bits) (j : Nat) : Row :=
  (List.range width).map fun i => (bit width db j i true,bit width db j i false)

def getDB (s : Shape) (p : Bits) : DB :=
  (List.range s.rows).map (getRow s.width (dbWord s p))

def getSteps (s : Shape) (p : Bits) : List Step := (List.range s.d).map (getStep s p)

def hasSlot (s : Shape) (p : Bits) (j i : Nat) (b : Bool) : Bool :=
  (List.finRange s.q).any fun k =>
    let w := literalSlot s p j k.val
    slotActive w && (slotLiteral w).index==i && (slotLiteral w).positive==b

def initialOK (s : Shape) (p : Bits) (j : Nat) : Bool :=
  (List.finRange s.width).all fun i =>
    (bit s.width (dbWord s p) j i.val true==hasSlot s p j i.val true) &&
    (bit s.width (dbWord s p) j i.val false==hasSlot s p j i.val false)

def derivedOK (s : Shape) (p : Bits) (i : Nat) : Bool :=
  let st := getStep s p i
  let db := dbWord s p
  Mask.flatValid s.width (s.m+i) db st &&
    (Mask.flatResolved s.width db st == rowBits (getRow s.width db (s.m+i)))

def emptyOK (s : Shape) (p : Bits) (j : Nat) : Bool :=
  (List.finRange s.width).all fun i =>
    !bit s.width (dbWord s p) j i.val true &&
    !bit s.width (dbWord s p) j i.val false

def bodyOK (x : Bits) (s : Shape) (p : Bits) : Bool :=
  x.length≤s.q && s.rows≤s.q && p.length==s.payloadSize &&
  formulaCode (original s p)==x &&
  (List.finRange s.m).all (fun j => initialOK s p j.val) &&
  (List.finRange s.d).all (fun j => derivedOK s p j.val) &&
  (List.finRange s.rows).any (fun j => emptyOK s p j.val)

def verify (x w : Bits) : Bool :=
  headerOK w && bodyOK x (readShape w) (payload w)

theorem original_length (s : Shape) (p : Bits) : (original s p).length=s.m := by
  simp [original]

theorem row_length (w : Nat) (db : Bits) (j : Nat) : (getRow w db j).length=w := by
  simp [getRow]

theorem db_length (s : Shape) (p : Bits) : (getDB s p).length=s.rows := by simp [getDB]

theorem steps_length (s : Shape) (p : Bits) : (getSteps s p).length=s.d := by simp [getSteps]

theorem rect (s : Shape) (p : Bits) : Rect s.width (getDB s p) := by
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  exact row_length _ _ _

theorem row_at (s : Shape) (p : Bits) (j : Nat) (hj : j<s.rows) :
    (getDB s p)[j]'(by rw [db_length]; exact hj)=getRow s.width (dbWord s p) j := by
  simp [getDB]

theorem step_at (s : Shape) (p : Bits) (i : Nat) (hi : i<s.d) :
    (getSteps s p)[i]'(by rw [steps_length]; exact hi)=getStep s p i := by simp [getSteps]

theorem row_has (width : Nat) (db : Bits) (j i : Nat) (b : Bool) (hi : i<width) :
    Mask.hasBit (getRow width db j) i b=bit width db j i b := by
  cases b <;> simp [Mask.hasBit,Mask.entry,getRow,hi]

theorem row_has_absent (width : Nat) (db : Bits) (j i : Nat) (b : Bool) (hi : width≤i) :
    Mask.hasBit (getRow width db j) i b=false := by
  have h : (getRow width db j)[i]?=none := List.getElem?_eq_none (by rw [row_length]; exact hi)
  cases b <;> simp [Mask.hasBit,Mask.entry,h]

theorem slot_literal_bound (s : Shape) (p : Bits) (j k : Nat) :
    (slotLiteral (literalSlot s p j k)).index<s.width := by
  have h := Printer.leading_le_length ((literalSlot s p j k).drop 2)
  have l : (literalSlot s p j k).length≤s.q+2 := by
    simp only [literalSlot,chunk,Shape.slotSize,List.length_take]
    exact Nat.min_le_left _ _
  simp only [slotLiteral,List.length_drop,Shape.width] at *
  omega

theorem original_bounded (s : Shape) (p : Bits) :
    BooleanPolynomial.Bounded s.width (original s p) := by
  intro c hc l hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨k,_,h⟩ := List.mem_filterMap.mp hl
  change (if slotActive (literalSlot s p j k) then some (slotLiteral (literalSlot s p j k)) else none)=some l at h
  split at h
  · rw [←Option.some.inj h]
    exact slot_literal_bound _ _ _ _
  · contradiction

end PvsNP.CNF.ResolutionProof.Trace
