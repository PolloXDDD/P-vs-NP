import PvsNP.ResolutionTraceBuild

/-! Explicit producer for padded rectangular trace certificates.
The producer may use exponential proof search, but the verifier's
transition polynomial is in the actual two input word lengths. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open Printer (leadingOnes)
open Mask (Row DB rowBits dbBits Rect bit)

def fixedUnary (q n : Nat) : Bits := List.replicate n true++List.replicate (q-n) false

theorem fixed_length (q n : Nat) (h : n≤q) : (fixedUnary q n).length=q := by
  simp [fixedUnary]; omega

theorem leading_false (n : Nat) : leadingOnes (List.replicate n false)=0 := by
  cases n <;> rfl

theorem leading_fixed (q n : Nat) : leadingOnes (fixedUnary q n)=n := by
  have h (n : Nat) (r : Bits) : leadingOnes (List.replicate n true++r)=n+leadingOnes r := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ,List.cons_append,Printer.leadingOnes,ih]
      omega
  rw [fixedUnary,h,leading_false,Nat.add_zero]

def encodeSlot (q : Nat) : Option Literal → Bits
  | none => List.replicate (q+2) false
  | some l => true::l.positive::fixedUnary q l.index

theorem slot_code_length (q : Nat) (l : Option Literal)
    (h : ∀ t,l=some t → t.index≤q) : (encodeSlot q l).length=q+2 := by
  cases l with
  | none => simp [encodeSlot]
  | some l =>
    simp [encodeSlot,fixed_length q l.index (h l rfl)]

theorem slot_decode (q : Nat) (l : Option Literal) :
    (if slotActive (encodeSlot q l) then some (slotLiteral (encodeSlot q l)) else none)=l := by
  cases l with
  | none => rfl
  | some l =>
    simp [encodeSlot,slotActive,slotLiteral,leading_fixed]

def encodeClause (q : Nat) (c : Clause) : Bits :=
  (List.range q).flatMap fun k => encodeSlot q c[k]?

def encodeOriginal (q : Nat) (f : Formula) : Bits := f.flatMap (encodeClause q)

def encodeRecord (q : Nat) (s : Step) : Bits :=
  fixedUnary q s.pivot++fixedUnary q s.pos++fixedUnary q s.neg

def encodeSteps (q : Nat) (ss : List Step) : Bits := ss.flatMap (encodeRecord q)

def encodePayload (q : Nat) (f : Formula) (ss : List Step) (g : DB) : Bits :=
  encodeOriginal q f++dbBits g++encodeSteps q ss

def encode (q : Nat) (f : Formula) (ss : List Step) (g : DB) : Bits :=
  encodeNats [q,f.length,ss.length]++encodePayload q f ss g

theorem flat_length {A : Type} (xs : List A) (enc : A → Bits) (n : Nat)
    (fit : ∀ a∈xs,(enc a).length=n) : (xs.flatMap enc).length=n*xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,fit a (by simp),
      ih (fun b hb => fit b (by simp [hb])),List.length_cons,Nat.mul_succ]
    omega

theorem chunk_flatMap {A : Type} (xs : List A) (enc : A → Bits) (n i : Nat) (tail : Bits)
    (fit : ∀ a∈xs,(enc a).length=n) (hi : i<xs.length) :
    chunk (xs.flatMap enc++tail) n i=enc xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      unfold chunk
      rw [Nat.mul_zero,List.drop_zero,List.flatMap_cons,List.append_assoc,←fit a (by simp)]
      simp
    | succ i =>
      have len := fit a (by simp)
      have off : n*(i+1)=(enc a).length+n*i := by rw [len,Nat.mul_succ,Nat.add_comm]
      have lt : i<as.length := by simp at hi; omega
      unfold chunk
      rw [List.flatMap_cons,List.append_assoc,off,List.drop_append]
      simp only [len,Nat.add_sub_cancel_left]
      have hdrop : (enc a).drop (n+n*i)=[] := List.drop_eq_nil_of_le (by rw [len]; omega)
      rw [hdrop,List.nil_append]
      exact ih i (fun b hb => fit b (by simp [hb])) lt

theorem clause_code_length (q : Nat) (c : Clause) (fit : ∀ l∈c,l.index≤q) :
    (encodeClause q c).length=(q+2)*q := by
  unfold encodeClause
  rw [flat_length _ _ (q+2),List.length_range]
  intro k _
  exact slot_code_length q _ (fun l h => fit l (List.mem_of_getElem? h))

theorem original_code_length (q : Nat) (f : Formula) (fit : ∀ c∈f,∀ l∈c,l.index≤q) :
    (encodeOriginal q f).length=(q+2)*(q*f.length) := by
  unfold encodeOriginal
  rw [flat_length _ _ ((q+2)*q),Nat.mul_assoc]
  exact fun c hc => clause_code_length q c (fit c hc)

theorem record_length (q : Nat) (s : Step) (h : s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q) :
    (encodeRecord q s).length=3*q := by
  simp [encodeRecord,fixed_length q _ h.1,fixed_length q _ h.2.1,fixed_length q _ h.2.2]
  omega

theorem steps_code_length (q : Nat) (ss : List Step)
    (fit : ∀ s∈ss,s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q) :
    (encodeSteps q ss).length=3*q*ss.length :=
  flat_length _ _ _ (fun s hs => record_length q s (fit s hs))

theorem collect_prefix {A : Type} (xs : List A) (q : Nat) :
    (List.range q).filterMap (fun i => xs[i]?)=xs.take q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.range_succ,List.filterMap_append,ih]
    by_cases h : q<xs.length
    · rw [List.take_succ_eq_append_getElem h]
      simp only [List.filterMap_cons,List.filterMap_nil,List.getElem?_eq_getElem h]
    · have e : xs[q]?=none := List.getElem?_eq_none (by omega)
      simp [e,List.take_of_length_le (by omega : xs.length≤q),
        List.take_of_length_le (by omega : xs.length≤q+1)]

theorem filterMap_eq_on {A B : Type} (xs : List A) (f g : A → Option B)
    (h : ∀ x∈xs,f x=g x) : xs.filterMap f=xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem clause_decode (q : Nat) (f : Formula) (tail : Bits) (j : Nat)
    (hj : j<f.length) (size : ∀ c∈f,c.length≤q) (fit : ∀ c∈f,∀ l∈c,l.index≤q) :
    originalClause ⟨q,f.length,0⟩ (encodeOriginal q f++tail) j=f[j] := by
  unfold originalClause
  have outer : chunk (encodeOriginal q f++tail) ((q+2)*q) j=encodeClause q f[j] :=
    chunk_flatMap f (encodeClause q) _ j tail
      (fun c hc => clause_code_length q c (fit c hc)) hj
  have eq : (List.range q).filterMap (fun k =>
      if slotActive (literalSlot ⟨q,f.length,0⟩ (encodeOriginal q f++tail) j k) then
        some (slotLiteral (literalSlot ⟨q,f.length,0⟩ (encodeOriginal q f++tail) j k))
      else none)=(List.range q).filterMap (fun k => f[j][k]?) := by
    apply filterMap_eq_on
    intro k hk
    have lt := List.mem_range.mp hk
    have inner : literalSlot ⟨q,f.length,0⟩ (encodeOriginal q f++tail) j k=encodeSlot q f[j][k]? := by
      unfold literalSlot
      change chunk (chunk (encodeOriginal q f++tail) ((q+2)*q) j) (q+2) k=_
      rw [outer]
      have h := chunk_flatMap (List.range q) (fun k => encodeSlot q f[j][k]?) (q+2) k []
        (fun z _ => slot_code_length q _ (fun l e => fit f[j] (List.getElem_mem hj) l (List.mem_of_getElem? e)))
        (by simpa using lt)
      simpa [encodeClause] using h
    rw [inner,slot_decode]
  rw [eq,collect_prefix,List.take_of_length_le (size _ (List.getElem_mem hj))]

theorem original_decode (q : Nat) (f : Formula) (d : Nat) (tail : Bits)
    (size : ∀ c∈f,c.length≤q) (fit : ∀ c∈f,∀ l∈c,l.index≤q) :
    original ⟨q,f.length,d⟩ (encodeOriginal q f++tail)=f := by
  apply List.ext_getElem
  · simp [original_length]
  · intro i hi hj
    have e := original_clause_at ⟨q,f.length,d⟩ (encodeOriginal q f++tail) i hj
    rw [e]
    exact clause_decode q f tail i hj size fit

theorem dbWord_encode (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (fit : ∀ c∈f,∀ l∈c,l.index≤q) (rect : Rect (q+1) g)
    (len : g.length=f.length+ss.length) :
    dbWord ⟨q,f.length,ss.length⟩ (encodePayload q f ss g)=dbBits g := by
  unfold dbWord encodePayload
  have orig := original_code_length q f fit
  have db := Mask.db_bits_length rect
  simp only [Shape.origSize,Shape.slotSize,Shape.dbSize,Shape.width,Shape.rows]
  rw [List.append_assoc,←orig,List.drop_append_length,←len,←db,List.take_append_length]

theorem stepsWord_encode (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (fit : ∀ c∈f,∀ l∈c,l.index≤q) (rect : Rect (q+1) g)
    (len : g.length=f.length+ss.length) :
    stepsWord ⟨q,f.length,ss.length⟩ (encodePayload q f ss g)=encodeSteps q ss := by
  unfold stepsWord encodePayload
  have orig := original_code_length q f fit
  have db := Mask.db_bits_length rect
  simp only [Shape.origSize,Shape.slotSize,Shape.dbSize,Shape.width,Shape.rows]
  rw [←orig,←len,←db]
  simp

theorem getDB_encode (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (fit : ∀ c∈f,∀ l∈c,l.index≤q) (rect : Rect (q+1) g)
    (len : g.length=f.length+ss.length) :
    getDB ⟨q,f.length,ss.length⟩ (encodePayload q f ss g)=g := by
  apply List.ext_getElem
  · rw [db_length]; exact len.symm
  · intro j hj hj'
    rw [row_at _ _ _ (by simpa [Shape.rows,len] using hj'),
      dbWord_encode q f ss g fit rect len]
    apply List.ext_getElem
    · rw [row_length,rect _ (List.getElem_mem hj')]
      rfl
    · intro i hi hi'
      have lt : i<q+1 := by simpa [row_length,Shape.width] using hi
      apply Prod.ext
      · have h := Mask.db_bit_lookup rect j i true hj' lt
        simp only [getRow,List.getElem_map,List.getElem_range,Shape.width]
        change bit (q+1) (dbBits g) j i true=(g[j][i]).1
        simp only [bit,h,Option.getD_some,Mask.hasBit,ite_true,Mask.entry,List.getElem?_eq_getElem hi']
      · have h := Mask.db_bit_lookup rect j i false hj' lt
        simp only [getRow,List.getElem_map,List.getElem_range,Shape.width]
        change bit (q+1) (dbBits g) j i false=(g[j][i]).2
        simp only [bit,h,Option.getD_some,Mask.hasBit,Bool.false_eq_true,ite_false,
          Mask.entry,List.getElem?_eq_getElem hi']

theorem record_decode (q : Nat) (s : Step) (h : s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q) :
    (⟨leadingOnes (chunk (encodeRecord q s) q 0),
      leadingOnes (chunk (encodeRecord q s) q 1),
      leadingOnes (chunk (encodeRecord q s) q 2)⟩ : Step)=s := by
  have e : encodeRecord q s=[s.pivot,s.pos,s.neg].flatMap (fixedUnary q) := by simp [encodeRecord]
  have l : ∀ i∈[s.pivot,s.pos,s.neg],(fixedUnary q i).length=q := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact fixed_length q _ h.1
    · exact fixed_length q _ h.2.1
    · exact fixed_length q _ h.2.2
  have e0 := chunk_flatMap [s.pivot,s.pos,s.neg] (fixedUnary q) q 0 [] l (by simp)
  have e1 := chunk_flatMap [s.pivot,s.pos,s.neg] (fixedUnary q) q 1 [] l (by simp)
  have e2 := chunk_flatMap [s.pivot,s.pos,s.neg] (fixedUnary q) q 2 [] l (by simp)
  rw [List.append_nil,←e] at e0 e1 e2
  rw [e0,e1,e2]
  simp only [List.getElem_cons_zero,List.getElem_cons_succ,leading_fixed]

theorem getSteps_encode (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (fit : ∀ c∈f,∀ l∈c,l.index≤q) (rect : Rect (q+1) g)
    (len : g.length=f.length+ss.length)
    (fields : ∀ s∈ss,s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q) :
    getSteps ⟨q,f.length,ss.length⟩ (encodePayload q f ss g)=ss := by
  apply List.ext_getElem
  · simp [steps_length]
  · intro i hi hj
    rw [step_at _ _ _ hj]
    unfold getStep
    rw [stepsWord_encode q f ss g fit rect len]
    have e := chunk_flatMap ss (encodeRecord q) (3*q) i []
      (fun s hs => record_length q s (fields s hs)) hj
    have e' : chunk (encodeSteps q ss) (3*q) i=encodeRecord q ss[i] := by simpa [encodeSteps] using e
    change Step.mk (leadingOnes (chunk (chunk (encodeSteps q ss) (3*q) i) q 0))
      (leadingOnes (chunk (chunk (encodeSteps q ss) (3*q) i) q 1))
      (leadingOnes (chunk (chunk (encodeSteps q ss) (3*q) i) q 2))=ss[i]
    rw [e']
    exact record_decode q ss[i] (fields _ (List.getElem_mem hj))

end PvsNP.CNF.ResolutionProof.Trace
