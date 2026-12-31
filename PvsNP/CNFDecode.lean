import PvsNP.CNFParse

/-! A total executable parser for the actual unary-return CNF code.
Every successful parse reconstructs its precise input; every
canonical word parses, even with empty or duplicate clauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.Decode

def unaryEnd (n : Nat) : Bits := List.replicate n true++[false]

def readUnary : Bits → Option (Nat × Bits)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (readUnary xs).map (fun (n,r) => (n+1,r))

theorem unary_read (n : Nat) (xs : Bits) :
    readUnary (unaryEnd n++xs)=some (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readUnary (unaryEnd n++xs)).map (fun (k,r) => (k+1,r))=_
    rw [ih]
    rfl

theorem unary_shape {x r : Bits} {n : Nat} (h : readUnary x=some (n,r)) :
    x=unaryEnd n++r := by
  induction x generalizing n r with
  | nil => contradiction
  | cons b xs ih =>
    cases b with
    | false =>
      have e : (0,xs)=(n,r) := Option.some.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    | true =>
      cases e : readUnary xs with
      | none => simp [readUnary,e] at h
      | some z =>
        obtain ⟨k,t⟩ := z
        simp [readUnary,e] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih e]
        rfl

/-- The leading literal marker has already been consumed. -/
def readLiteral : Bits → Option (Literal × Bits)
  | [] => none
  | sign::xs => do
    let (n,ys) ← readUnary xs
    let (k,zs) ← readUnary ys
    if n=k then some (⟨n,sign⟩,zs) else none

theorem read_literal_code (l : Literal) (rest : Bits) :
    readLiteral (l.positive::(unaryEnd l.index++unaryEnd l.index++rest))=some (l,rest) := by
  rw [List.append_assoc]
  simp [readLiteral,unary_read]

theorem literal_shape {xs r : Bits} {l : Literal} (h : readLiteral xs=some (l,r)) :
    true::xs=litCode l++r := by
  cases xs with
  | nil => contradiction
  | cons sign xs =>
    cases e : readUnary xs with
    | none => simp [readLiteral,e] at h
    | some pair =>
      obtain ⟨n,ys⟩ := pair
      cases e2 : readUnary ys with
      | none => simp [readLiteral,e,e2] at h
      | some pair =>
        obtain ⟨k,zs⟩ := pair
        by_cases eq : n=k
        · subst k
          simp [readLiteral,e,e2] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [unary_shape e,unary_shape e2]
          simp [litCode,unaryEnd,List.append_assoc]
        · simp [readLiteral,e,e2,eq] at h

def parseLoop : Nat → Bits → Clause → Option Formula
  | 0,_,_ => none
  | _+1,[],rev => if rev=[] then some [] else none
  | k+1,false::xs,rev => (parseLoop k xs []).map (rev.reverse::·)
  | k+1,true::xs,rev => do
    let (l,rest) ← readLiteral xs
    parseLoop k rest (l::rev)

theorem parse_shape {k : Nat} {x : Bits} {rev : Clause} {f : Formula}
    (h : parseLoop k x rev=some f) :
    formulaCode f=rev.reverse.flatMap litCode++x := by
  induction k generalizing x rev f with
  | zero => contradiction
  | succ k ih =>
    cases x with
    | nil =>
      by_cases e : rev=[]
      · subst rev
        simp [parseLoop] at h
        subst f
        rfl
      · simp [parseLoop,e] at h
    | cons b xs =>
      cases b with
      | false =>
        cases e : parseLoop k xs [] with
        | none => simp [parseLoop,e] at h
        | some t =>
          simp [parseLoop,e] at h
          subst f
          have eq := ih e
          simp [formulaCode,clauseCode,List.append_assoc]
          exact eq
      | true =>
        cases e : readLiteral xs with
        | none => simp [parseLoop,e] at h
        | some p =>
          obtain ⟨l,rest⟩ := p
          have h' : parseLoop k rest (l::rev)=some f := by simpa [parseLoop,e] using h
          rw [ih h',literal_shape e]
          simp [List.append_assoc]

theorem parse_clause (ls rev : Clause) (rest : Bits) (k : Nat) :
    parseLoop (ls.length+1+k) (ls.flatMap litCode++false::rest) rev=
      (parseLoop k rest []).map ((rev.reverse++ls)::·) := by
  induction ls generalizing rev with
  | nil =>
    change parseLoop (1+k) (false::rest) rev=_
    rw [Nat.add_comm]
    simp [parseLoop]
  | cons l ls ih =>
    have e : litCode l++(ls.flatMap litCode++false::rest)=
        true::l.positive::(unaryEnd l.index++unaryEnd l.index++(ls.flatMap litCode++false::rest)) := by
      simp [litCode,unaryEnd,List.append_assoc]
    rw [List.flatMap_cons,List.append_assoc,e]
    rw [List.length_cons,show ls.length+1+1+k=ls.length+1+k+1 by omega,parseLoop]
    simp only [read_literal_code]
    change parseLoop (ls.length+1+k) (ls.flatMap litCode++false::rest) (l::rev)=_
    rw [ih]
    simp [List.append_assoc]

def tokens : Formula → Nat
  | [] => 0
  | c::cs => c.length+1+tokens cs

theorem parse_formula (f : Formula) (extra : Nat) :
    parseLoop (tokens f+1+extra) (formulaCode f) []=some f := by
  induction f with
  | nil =>
    change parseLoop (1+extra) [] []=some []
    rw [Nat.add_comm]
    rfl
  | cons c cs ih =>
    unfold tokens formulaCode
    change parseLoop (c.length+1+tokens cs+1+extra)
      (clauseCode c++formulaCode cs) []=_
    rw [show c.length+1+tokens cs+1+extra=c.length+1+(tokens cs+1+extra) by omega]
    unfold clauseCode
    rw [List.append_assoc]
    change parseLoop _ (c.flatMap litCode++false::formulaCode cs) []=_
    rw [parse_clause,ih]
    rfl

theorem tokens_bound (f : Formula) : tokens f≤(formulaCode f).length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    change c.length+1+tokens cs≤(clauseCode c++formulaCode cs).length
    rw [List.length_append,clause_length]
    omega

def decodeFormula (x : Bits) : Option Formula := parseLoop (x.length+1) x []

theorem decode_formulaCode (f : Formula) : decodeFormula (formulaCode f)=some f := by
  unfold decodeFormula
  have h := tokens_bound f
  rw [show (formulaCode f).length+1=tokens f+1+((formulaCode f).length-tokens f) by omega]
  exact parse_formula f _

theorem decode_sound {x : Bits} {f : Formula} (h : decodeFormula x=some f) :
    formulaCode f=x := by
  exact parse_shape h

theorem decode_iff (f : Formula) (x : Bits) :
    decodeFormula x=some f ↔ formulaCode f=x :=
  ⟨decode_sound,fun h => h ▸ decode_formulaCode f⟩

theorem decode_none_iff (x : Bits) :
    decodeFormula x=none ↔ ¬∃ f : Formula,x=formulaCode f := by
  constructor
  · intro h
    rintro ⟨f,rfl⟩
    rw [decode_formulaCode] at h
    contradiction
  · intro h
    cases e : decodeFormula x with
    | none => rfl
    | some f => exact False.elim (h ⟨f,(decode_sound e).symm⟩)

end PvsNP.CNF.Decode
