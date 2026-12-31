import PvsNP.ResolutionMaskBuild
import PvsNP.Printer.UnaryRead

/-! A real polynomial-transition local inference checker.
The first word contains five unary-delimited header fields
(width, row count, pivot, positive index, negative index).
The second word is a rectangular Boolean database followed
by a claimed resolvent row. All lengths and references are
checked; the actual row is recomputed by the word program. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Mask
open Printer
variable {X : Type} {Γ : Context X}

def tailField (w : Bits) : Bits := w.drop (leadingOnes w+1)

def tails : Nat → Bits → Bits
  | 0,w => w
  | k+1,w => tails k (tailField w)

def field (w : Bits) (k : Nat) : Nat := leadingOnes (tails k w)

def fieldsOK : Nat → Bits → Bool
  | 0,w => w.isEmpty
  | k+1,w => (w[leadingOnes w]?==some false) && fieldsOK k (tailField w)

theorem tails_builder {w : X → Bits} (hw : Build Γ w) (k : Nat) :
    Build Γ (fun x => tails k (w x)) := by
  induction k generalizing Γ X w with
  | zero => exact hw
  | succ k ih => exact ih (unary_rest hw)

theorem field_builder {w : X → Bits} (hw : Build Γ w) (k : Nat) :
    Number Γ (fun x => field (w x) k) := leading_builder (tails_builder hw k)

theorem fields_builder {w : X → Bits} (hw : Build Γ w) (k : Nat) :
    Flag Γ (fun x => fieldsOK k (w x)) := by
  induction k generalizing w with
  | zero =>
    exact (hw.test none).congr (fun x => by cases w x <;> rfl)
  | succ k ih =>
    exact ((unary_delimiter hw).and (ih (unary_rest hw))).congr (fun x => by
      simp [fieldsOK,tailField,Bool.beq_eq_decide_eq])

theorem leading_unary (n : Nat) (r : Bits) :
    leadingOnes (ResolutionProof.unary n++r)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change leadingOnes (ResolutionProof.unary n++r)+1=n+1
    rw [ih]

theorem drop_unary (n : Nat) (r : Bits) :
    tailField (ResolutionProof.unary n++r)=r := by
  unfold tailField
  rw [leading_unary]
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem delim_unary (n : Nat) (r : Bits) :
    (ResolutionProof.unary n++r)[leadingOnes (ResolutionProof.unary n++r)]?=some false := by
  rw [leading_unary]
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem fields_code (ns : List Nat) : fieldsOK ns.length (encodeNats ns)=true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change fieldsOK (ns.length+1) (ResolutionProof.unary n++encodeNats ns)=true
    rw [fieldsOK,delim_unary,drop_unary,ih]
    rfl

theorem field_code (ns : List Nat) (i : Nat) (h : i<ns.length) :
    field (encodeNats ns) i=ns[i] := by
  induction ns generalizing i with
  | nil => simp at h
  | cons n ns ih =>
    cases i with
    | zero => exact leading_unary n (encodeNats ns)
    | succ i =>
      change leadingOnes (tails i (tailField (ResolutionProof.unary n++encodeNats ns)))=_
      rw [drop_unary]
      exact ih i (by simp at h; omega)

def header (width rows : Nat) (s : Step) : Bits :=
  encodeNats [width,rows,s.pivot,s.pos,s.neg]

def localCheck (h w : Bits) : Bool :=
  let width := field h 0
  let rows := field h 1
  let s : Step := ⟨field h 2,field h 3,field h 4⟩
  let len := 2*width*rows
  let db := w.take len
  let claimed := w.drop len
  fieldsOK 5 h && (w.length==2*width*(rows+1)) &&
    flatValid width rows db s && (flatResolved width db s==claimed)

theorem local_builder : Flag twoInput (fun p => localCheck p.1 p.2) := by
  let width := fun p : Bits × Bits => field p.1 0
  let rows := fun p : Bits × Bits => field p.1 1
  let s := fun p : Bits × Bits => (⟨field p.1 2,field p.1 3,field p.1 4⟩ : Step)
  have hw : Number twoInput width := field_builder two_left 0
  have hr : Number twoInput rows := field_builder two_left 1
  have hx : Number twoInput (fun p => (s p).pivot) := field_builder two_left 2
  have hp : Number twoInput (fun p => (s p).pos) := field_builder two_left 3
  have hn : Number twoInput (fun p => (s p).neg) := field_builder two_left 4
  have len := ((Number.const 2).mul hw).mul hr
  have full := ((Number.const 2).mul hw).mul hr.succ
  have db := two_right.take len
  have claim := two_right.drop len.word
  have claim' : Build twoInput (fun p => p.2.drop (2*width p*rows p)) :=
    claim.congr (fun _ => by simp)
  have v := valid_builder hw hr db hx hp hn
  have r := resolved_builder hw db hx hp hn
  have eq := Flag.equalWords r claim'
  have sz := two_right.length.eq full
  have fmt := fields_builder two_left 5
  apply (((fmt.and sz).and v).and eq).congr
  intro p
  simp [localCheck,width,rows,s,Bool.beq_eq_decide_eq]

theorem local_machine :
    ∃ (m : Machine) (p : Bound),∀ h w,
      m.eval h w (p.atSize (h.length+w.length))=some (localCheck h w) :=
  local_builder.twoMachine

theorem row_bits_injective {a b : Row} (h : rowBits a=rowBits b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons p r => cases p; contradiction
  | cons p a ih =>
    obtain ⟨p,n⟩ := p
    cases b with
    | nil => contradiction
    | cons q b =>
      obtain ⟨q,m⟩ := q
      simp [rowBits] at h
      obtain ⟨rfl,rfl,e⟩ := h
      rw [ih e]

theorem local_exact {width : Nat} {db : DB} (fit : Rect width db) (s : Step)
    (child : Row) (clen : child.length=width) :
    localCheck (header width db.length s) (dbBits db++rowBits child)=true ↔
      step width db s=some (db++[child]) := by
  let ns := [width,db.length,s.pivot,s.pos,s.neg]
  have f0 : field (header width db.length s) 0=width := field_code ns 0 (by simp [ns])
  have f1 : field (header width db.length s) 1=db.length := field_code ns 1 (by simp [ns])
  have f2 : field (header width db.length s) 2=s.pivot := field_code ns 2 (by simp [ns])
  have f3 : field (header width db.length s) 3=s.pos := field_code ns 3 (by simp [ns])
  have f4 : field (header width db.length s) 4=s.neg := field_code ns 4 (by simp [ns])
  have fmt : fieldsOK 5 (header width db.length s)=true := fields_code ns
  have dl := db_bits_length fit
  have ln : (dbBits db++rowBits child).length=2*width*(db.length+1) := by
    rw [List.length_append,dl,row_bits_length,clen,Nat.mul_succ]
  have pre : (dbBits db++rowBits child).take (2*width*db.length)=dbBits db := by rw [←dl]; simp
  have post : (dbBits db++rowBits child).drop (2*width*db.length)=rowBits child := by rw [←dl]; simp
  simp only [localCheck,f0,f1,f2,f3,f4,fmt,ln,beq_self_eq_true,Bool.true_and,pre,post]
  have e : ({pivot:=s.pivot,pos:=s.pos,neg:=s.neg}:Step)=s := by cases s; rfl
  rw [e]
  by_cases hp : s.pos<db.length
  · by_cases hn : s.neg<db.length
    · rw [flat_valid_exact fit s hp hn,flat_resolved_exact fit s hp hn]
      unfold step
      simp only [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hn]
      by_cases v : validRow s.pivot db[s.pos] db[s.neg]
      · simp [v]
        exact ⟨row_bits_injective,congrArg rowBits⟩
      · simp [v]
    · simp [flatValid,hn,step,List.getElem?_eq_getElem hp]
  · simp [flatValid,hp,step]


/-- The accepted local relation is realized by a single original
machine with a fixed polynomial transition bound. -/
theorem local_transition_exact :
    ∃ (m : Machine) (p : Bound),∀ (width : Nat) (db : DB) (s : Step) (child : Row),
      Rect width db → child.length=width →
      let h := header width db.length s
      let w := dbBits db++rowBits child
      m.eval h w (p.atSize (h.length+w.length))=some true ↔
        step width db s=some (db++[child]) := by
  obtain ⟨m,p,ok⟩ := local_machine
  refine ⟨m,p,fun width db s child fit clen => ?_⟩
  dsimp only
  rw [ok,Option.some.injEq]
  exact local_exact fit s child clen

/-- This is a conditional route to NP membership of the complement,
not a claim that either missing premise has been established. -/
theorem complement_inNP_of_builder
    (built : Flag twoInput (fun p => Mask.verifyComplement p.1 p.2))
    (size : Bound)
    (short : ∀ x,¬LanguageOfCNF x → ∃ w : Bits,
      w.length≤size.atSize x.length ∧ Mask.verifyComplement x w=true) :
    InNP (fun x => ¬LanguageOfCNF x) := by
  obtain ⟨m,p,e⟩ := built.twoMachine
  refine ⟨size,m,p,?_,?_⟩
  · intro x w
    exact ⟨_,e x w⟩
  · intro x
    constructor
    · intro h
      obtain ⟨w,len,ok⟩ := short x h
      exact ⟨w,len,(e x w).trans (congrArg some ok)⟩
    · rintro ⟨w,_,yes⟩
      exact Mask.complement_sound (Option.some.inj ((e x w).symm.trans yes))

end PvsNP.CNF.ResolutionProof.Mask
