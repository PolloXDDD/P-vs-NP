import PvsNP.Lookup.Verifier

/-!
An explicit unary-index CNF verifier using the original finite transition
model. The input carries the return path of each certificate-head access;
each transition consumes exactly one input bit until a halting query.
-/
set_option autoImplicit false
namespace PvsNP.CNF
open Lookup (Reads reads_load)

structure Literal where
  index : Nat
  positive : Bool
  deriving DecidableEq, Repr
abbrev Clause := List Literal
abbrev Formula := List Clause

def litCode (l : Literal) : Bits :=
  [true,l.positive] ++ List.replicate l.index true ++ [false] ++
    List.replicate l.index true ++ [false]

def clauseCode (c : Clause) : Bits :=
  c.flatMap litCode ++ [false]

def formulaCode (f : Formula) : Bits := f.flatMap clauseCode

inductive Status where
  | fresh | unsat | sat
  deriving DecidableEq
inductive Phase where
  | boundary (s : Status)
  | sign (sat : Bool)
  | index (sat sign : Bool)
  | back (sat : Bool)
  deriving DecidableEq

def encode : Phase → Fin 11
  | .boundary .fresh => 0
  | .boundary .unsat => 1
  | .boundary .sat => 2
  | .sign false => 3
  | .sign true => 4
  | .index false false => 5
  | .index false true => 6
  | .index true false => 7
  | .index true true => 8
  | .back false => 9
  | .back true => 10

def decode : Fin 11 → Phase
  | 0 => .boundary .fresh
  | 1 => .boundary .unsat
  | 2 => .boundary .sat
  | 3 => .sign false
  | 4 => .sign true
  | 5 => .index false false
  | 6 => .index false true
  | 7 => .index true false
  | 8 => .index true true
  | 9 => .back false
  | _ => .back true

@[simp] theorem decode_encode (p : Phase) : decode (encode p) = p := by
  cases p with
  | boundary s => cases s <;> rfl
  | sign b | back b => cases b <;> rfl
  | index s b => cases s <;> cases b <;> rfl

def satisfied (s : Status) : Bool := s == .sat
def afterLiteral (b : Bool) : Status := if b then .sat else .unsat

/-- Each command either rejects or updates the finite state and certificate
    head. The input head always advances, and the work tape is unused. -/
def command (p : Phase) (a : Bool) (w : Symbol) : Option (Phase × Move) :=
  match p with
  | .boundary s =>
    if a then some (.sign (satisfied s),.stay)
    else if satisfied s then some (.boundary .fresh,.stay) else none
  | .sign sat => some (.index sat a,.stay)
  | .index sat sign =>
    if a then some (.index sat sign,.right)
    else match w with
      | none => none
      | some b => some (.back (sat || (b == sign)),.left)
  | .back sat =>
    if a then if w.isSome then some (.back sat,.left) else none
    else if w.isNone then some (.boundary (afterLiteral sat),.right) else none

def finish (p : Phase) : Bool := p == .boundary .fresh

def scan (w : Bits) (p : Phase) (i : Int) : Bits → Bool
  | [] => finish p
  | a :: xs =>
    match command p a (load w i) with
    | none => false
    | some (q,d) => scan w q (d.apply i) xs

abbrev verifier : Machine where
  q := 11
  start := encode (.boundary .fresh)
  transition := fun s a w _ =>
    let p := decode s
    match a with
    | none => .halt (finish p)
    | some b =>
      match command p b w with
      | none => .halt false
      | some (q,d) => .step (encode q) none .right d .stay

theorem scan_run (x w xs : Bits) (p : Phase) (c : Config 11) (extra : Nat)
    (rd : Reads (load x) c.input xs) (st : c.state = encode p) :
    verifier.run x w (xs.length+1+extra) c = some (scan w p c.cert xs) := by
  induction xs generalizing p c with
  | nil =>
    have h : load x c.input = none := rd.head
    rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm],
      Machine.run.eq_2 verifier,h,st]
    simp [scan]
  | cons a xs ih =>
    have h : load x c.input = some a := rd.head
    rw [show (a::xs).length+1+extra = (xs.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 verifier,h,st]
    simp only [decode_encode,scan]
    cases hc : command p a (load w c.cert) with
    | none => rfl
    | some pair =>
      obtain ⟨q,d⟩ := pair
      exact ih q (c.advance (encode q) none .right d .stay) rd.tail rfl

theorem eval_scan (x w : Bits) :
    verifier.eval x w (x.length+1) = some (scan w (.boundary .fresh) 0 x) :=
  scan_run x w x _ {state:=verifier.start} 0 (reads_load x) rfl

theorem verifier_total : Total verifier linear := by
  intro x w
  rw [linear_at]
  exact ⟨_,verifier.run_mono x w (n:=x.length+1) (by omega) _ _ (eval_scan x w)⟩

theorem load_nat (w : Bits) (i : Nat) : load w i = w[i]? := by simp [load,show ¬ (i : Int) < 0 by omega]

theorem scan_index (w xs : Bits) (sat sign : Bool) (i : Int) (n : Nat) :
    scan w (.index sat sign) i (List.replicate n true ++ xs) =
    scan w (.index sat sign) (i+n) xs := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    simp only [scan, command, ite_true, Move.apply]
    rw [ih]
    congr 1
    omega

/-- The return path consumes n ones while moving from n-1 to -1.
    The queried variable must have been inside the assignment tape. -/
theorem scan_back (w xs : Bits) (sat : Bool) (n : Nat) (h : n ≤ w.length) :
    scan w (.back sat) ((n : Int)-1) (List.replicate n true ++ false :: xs) =
      scan w (.boundary (afterLiteral sat)) 0 xs := by
  induction n with
  | zero => simp [scan,command,load,Move.apply]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    have ht : n < w.length := by omega
    have eq : ((n+1 : Nat) : Int)-1 = (n : Int) := by omega
    rw [eq]
    have nn : (load w (n : Int)).isSome = true := by
      rw [load_nat,List.getElem?_eq_getElem ht]
      rfl
    simp only [scan,command,ite_true,nn,Move.apply]
    exact ih (by omega)

/-- Exact verification of a literal block, including its physical return
    path. An absent variable rejects, even in a clause already satisfied. -/
theorem scan_literal (w xs : Bits) (s : Status) (l : Literal) :
    scan w (.boundary s) 0 (litCode l ++ xs) =
      match w[l.index]? with
      | none => false
      | some b => scan w (.boundary (afterLiteral (satisfied s || (b == l.positive)))) 0 xs := by
  simp only [litCode,List.append_assoc,List.cons_append,List.nil_append,
    scan,command,ite_true,Move.apply]
  rw [scan_index]
  simp only [Int.zero_add,scan,command,Bool.false_eq_true,ite_false,load_nat]
  cases h : w[l.index]? with
  | none => rfl
  | some b =>
    have len : l.index < w.length := by
      by_cases hn : l.index < w.length
      · exact hn
      · rw [List.getElem?_eq_none (by omega)] at h
        contradiction
    exact scan_back w xs _ l.index (by omega)

/-- Boolean semantics with an explicit check that every addressed variable
    exists. The initial accumulator records previous satisfied literals. -/
def clauseOK (w : Bits) (sat : Bool) : Clause → Bool
  | [] => sat
  | l :: c =>
    match w[l.index]? with
    | none => false
    | some b => clauseOK w (sat || (b == l.positive)) c

def check (w : Bits) (f : Formula) : Bool :=
  f.all (clauseOK w false)

@[simp] theorem satisfied_after (sat : Bool) :
    satisfied (afterLiteral sat) = sat := by cases sat <;> rfl

theorem scan_clause (w xs : Bits) (s : Status) (c : Clause) :
    scan w (.boundary s) 0 (clauseCode c ++ xs) =
      if clauseOK w (satisfied s) c then scan w (.boundary .fresh) 0 xs else false := by
  induction c generalizing s with
  | nil => cases s <;> rfl
  | cons l c ih =>
    change scan w (.boundary s) 0
      ((litCode l ++ c.flatMap litCode ++ [false]) ++ xs) = _
    rw [List.append_assoc,List.append_assoc,scan_literal]
    cases h : w[l.index]? with
    | none => simp [clauseOK,h]
    | some b =>
      simp only [clauseOK,h]
      simpa only [clauseCode,List.append_assoc,satisfied_after] using
        ih (afterLiteral (satisfied s || (b == l.positive)))

theorem scan_formula (w : Bits) (f : Formula) :
    scan w (.boundary .fresh) 0 (formulaCode f) = check w f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change scan w (.boundary .fresh) 0 (clauseCode c ++ formulaCode f) = _
    rw [scan_clause,ih]
    change (if clauseOK w false c then check w f else false) = check w (c::f)
    cases h : clauseOK w false c <;> simp [check,h]

theorem eval_formula (w : Bits) (f : Formula) :
    verifier.eval (formulaCode f) w ((formulaCode f).length+1) = some (check w f) := by
  rw [eval_scan,scan_formula]

theorem clauseOK_spec (w : Bits) (sat : Bool) (c : Clause) :
    clauseOK w sat c = true ↔
      (∀ l ∈ c, l.index < w.length) ∧
      (sat = true ∨ ∃ l ∈ c, w[l.index]? = some l.positive) := by
  induction c generalizing sat with
  | nil => simp [clauseOK]
  | cons l c ih =>
    cases h : w[l.index]? with
    | none =>
      have hn : ¬ l.index < w.length := by
        intro lt
        rw [List.getElem?_eq_getElem lt] at h
        contradiction
      simp [clauseOK,hn]
    | some b =>
      have lt : l.index < w.length := by
        by_cases hn : l.index < w.length
        · exact hn
        · rw [List.getElem?_eq_none (by omega)] at h
          contradiction
      rw [clauseOK,h,ih]
      simp only [List.mem_cons,forall_eq_or_imp,lt,true_and,
        Bool.or_eq_true,beq_iff_eq,exists_eq_or_imp,h,Option.some.injEq]
      rw [or_assoc]

/-- Ordinary CNF satisfiability over an unrestricted Boolean assignment.
    The variable index is zero-based. -/
def Satisfiable (f : Formula) : Prop :=
  ∃ a : Nat → Bool, ∀ c ∈ f, ∃ l ∈ c, a l.index = l.positive

theorem literal_length (l : Literal) : (litCode l).length = 2*l.index+4 := by
  simp [litCode]
  omega

theorem lit_lt_clause {l : Literal} {c : Clause} (h : l ∈ c) :
    l.index < (clauseCode c).length := by
  induction c with
  | nil => simp at h
  | cons a c ih =>
    simp only [List.mem_cons] at h
    simp only [clauseCode,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
      literal_length] at *
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem lit_lt_formula {l : Literal} {c : Clause} {f : Formula}
    (hc : c ∈ f) (hl : l ∈ c) : l.index < (formulaCode f).length := by
  induction f with
  | nil => simp at hc
  | cons a f ih =>
    simp only [List.mem_cons] at hc
    simp only [formulaCode,List.flatMap_cons,List.length_append] at *
    rcases hc with rfl | hc
    · have := lit_lt_clause hl; omega
    · have := ih hc; omega

theorem check_sound {w : Bits} {f : Formula} (h : check w f = true) : Satisfiable f := by
  refine ⟨fun i => w[i]?.getD false,fun c hc => ?_⟩
  have ok : clauseOK w false c = true := (List.all_eq_true.mp h) c hc
  obtain ⟨l,hl,read⟩ := ((clauseOK_spec w false c).mp ok).2.resolve_left (by decide)
  exact ⟨l,hl,by simp [read]⟩

theorem check_complete {f : Formula} (h : Satisfiable f) :
    ∃ w : Bits, w.length = (formulaCode f).length ∧ check w f = true := by
  obtain ⟨a,ha⟩ := h
  let n := (formulaCode f).length
  let w : Bits := List.ofFn (fun i : Fin n => a i.val)
  have len : w.length = n := by simp [w]
  have read (l : Literal) (c : Clause) (hc : c ∈ f) (hl : l ∈ c) :
      w[l.index]? = some (a l.index) := by
    have lt := lit_lt_formula hc hl
    rw [List.getElem?_eq_getElem (by omega : l.index < w.length)]
    simp [w]
  refine ⟨w,len,?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  apply (clauseOK_spec w false c).mpr
  refine ⟨fun l hl => by rw [len]; exact lit_lt_formula hc hl,Or.inr ?_⟩
  obtain ⟨l,hl,yes⟩ := ha c hc
  exact ⟨l,hl,(read l c hc hl).trans (congrArg some yes)⟩

/-- A bit-language accepted by the explicit linear-time verifier, with
    polynomial certificate length. Its restriction to the canonical
    formula encoding is exactly CNF satisfiability. -/
def LanguageOfCNF : Language :=
  fun x => ∃ w : Bits, w.length ≤ linear.atSize x.length ∧
    scan w (.boundary .fresh) 0 x = true

theorem language_in_np : InNP LanguageOfCNF := by
  refine ⟨linear,verifier,linear,verifier_total,fun x => ?_⟩
  have eq (w : Bits) : verifier.eval x w (linear.atSize (x.length+w.length)) =
      some (scan w (.boundary .fresh) 0 x) := by
    rw [linear_at]
    exact verifier.run_mono x w (n:=x.length+1) (by omega) _ _ (eval_scan x w)
  constructor
  · rintro ⟨w,len,yes⟩
    exact ⟨w,len,by rw [eq,yes]⟩
  · rintro ⟨w,len,yes⟩
    rw [eq] at yes
    exact ⟨w,len,Option.some.inj yes⟩

theorem language_iff_sat (f : Formula) : LanguageOfCNF (formulaCode f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨w,_,h⟩
    rw [scan_formula] at h
    exact check_sound h
  · intro h
    obtain ⟨w,len,yes⟩ := check_complete h
    exact ⟨w,by rw [len,linear_at]; omega,by rw [scan_formula]; exact yes⟩

/-- Count actual literal occurrences, including repeated variable names. -/
def literalCount (f : Formula) : Nat := (f.flatten).length

def indexSum (f : Formula) : Nat := (f.flatten.map Literal.index).sum

theorem clause_length (c : Clause) :
    (clauseCode c).length = 2*(c.map Literal.index).sum+4*c.length+1 := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [clauseCode,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil,literal_length,List.map_cons,List.sum_cons] at *
    omega

theorem formula_length (f : Formula) :
    (formulaCode f).length = 2*indexSum f+4*literalCount f+f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [formulaCode,List.flatMap_cons,List.length_append,clause_length,
      indexSum,literalCount,List.flatten_cons,List.map_append,List.sum_append,List.length_append,
      List.length_cons] at *
    omega

theorem indices_sum_le (ls : List Literal) (k : Nat)
    (h : ∀ l ∈ ls, l.index ≤ k) : (ls.map Literal.index).sum ≤ k*ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hd := h l (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- The explicit return path makes each literal cost linear in its unary
    index. With indices bounded by k, the total encoded cost is at most
    (2k+4) times the literal count plus the number of clauses. -/
theorem formula_length_le (f : Formula) (k : Nat)
    (h : ∀ l ∈ f.flatten, l.index ≤ k) :
    (formulaCode f).length ≤ (2*k+4)*literalCount f+f.length := by
  rw [formula_length]
  have sum : indexSum f ≤ k*literalCount f := indices_sum_le _ _ h
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

private def sample : Formula :=
  [[⟨0,true⟩,⟨2,false⟩],[⟨1,true⟩]]

#guard verifier.eval (formulaCode sample) [false,true,false] ((formulaCode sample).length+1) == some true
#guard verifier.eval (formulaCode sample) [false,false,true] ((formulaCode sample).length+1) == some false
#guard verifier.eval (formulaCode sample) [true,true] ((formulaCode sample).length+1) == some false
#guard verifier.eval (formulaCode [[]]) [] 2 == some false
#guard verifier.eval (formulaCode []) [] 1 == some true
#guard verifier.eval (formulaCode [[⟨0,true⟩],[⟨0,false⟩]]) [true] 100 == some false
#guard verifier.eval [true,true,true,false,false,false] [false,true] 7 == some false

end PvsNP.CNF
