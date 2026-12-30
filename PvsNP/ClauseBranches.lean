import PvsNP.UniversalDiagram

/-! A universal ordered program with two states per clause. Each
branch remembers whether its one clause has already been satisfied.
The universal quantifier is crucial: all branches see the same word. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching
open Residual (satisfies)
open VariableElimination (holds)

def clauseState {m : Nat} (j : Fin m) (hit : Bool) : Fin (2*m) :=
  ⟨2*j.val+(if hit then 1 else 0),by have h := j.isLt; cases hit <;> simp <;> omega⟩

def clauseIndex {m : Nat} (s : Fin (2*m)) : Fin m :=
  ⟨s.val/2,by have h := s.isLt; omega⟩

def clauseFlag {m : Nat} (s : Fin (2*m)) : Bool := s.val%2==1

theorem index_state {m : Nat} (j : Fin m) (b : Bool) :
    clauseIndex (clauseState j b)=j := by
  apply Fin.ext
  cases b <;> simp [clauseIndex,clauseState] <;> omega

theorem flag_state {m : Nat} (j : Fin m) (b : Bool) :
    clauseFlag (clauseState j b)=b := by
  cases b <;> simp [clauseFlag,clauseState] <;> omega

def hitAt (c : Clause) (j : Nat) (b : Bool) : Bool :=
  c.any fun l => l.index==j && l.positive==b

def readHit (c : Clause) (order : List Nat) (i : Nat) (b : Bool) : Bool :=
  match order[i]? with
  | none => false
  | some j => hitAt c j b

def seen (c : Clause) (order : List Nat) : Nat → Bits → Bool
  | _,[] => false
  | i,b::bs => readHit c order i b || seen c order (i+1) bs

def clauseProgram (f : Formula) (order : List Nat) : Program (2*f.length) :=
  ⟨(List.finRange f.length).map (fun j => clauseState j false),
    fun i s b =>
      [clauseState (clauseIndex s)
        (clauseFlag s || readHit f[(clauseIndex s).val] order i b)],
    clauseFlag⟩

theorem clause_step (f : Formula) (order : List Nat) (i : Nat)
    (j : Fin f.length) (flag b : Bool) :
    (clauseProgram f order).next i (clauseState j flag) b=
      [clauseState j (flag || readHit f[j.val] order i b)] := by
  simp [clauseProgram,index_state,flag_state]

theorem clause_run_single (f : Formula) (order : List Nat) (i : Nat)
    (j : Fin f.length) (flag : Bool) (bs : Bits) :
    run (clauseProgram f order) i [clauseState j flag] bs=
      [clauseState j (flag || seen f[j.val] order i bs)] := by
  induction bs generalizing i flag with
  | nil => simp [run,seen]
  | cons b bs ih =>
    simp only [run,move,List.flatMap_cons,List.flatMap_nil,List.append_nil,clause_step,seen]
    rw [ih,Bool.or_assoc]

theorem run_append_states {w : Nat} (p : Program w) (i : Nat)
    (a b : List (Fin w)) (bs : Bits) :
    run p i (a++b) bs=run p i a bs++run p i b bs := by
  induction bs generalizing i a b with
  | nil => rfl
  | cons v vs ih =>
    simp only [run,move,List.flatMap_append,ih]

theorem clause_run (f : Formula) (order : List Nat) (i : Nat)
    (js : List (Fin f.length)) (bs : Bits) :
    run (clauseProgram f order) i (js.map fun j => clauseState j false) bs=
      js.map (fun j => clauseState j (seen f[j.val] order i bs)) := by
  induction js with
  | nil =>
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ih => exact ih (i+1)
  | cons j js ih =>
    change run (clauseProgram f order) i
      ([clauseState j false]++js.map (fun j => clauseState j false)) bs=_
    rw [run_append_states,clause_run_single,ih]
    simp

theorem clause_reachable (f : Formula) (order : List Nat) (bs : Bits) :
    reachable (clauseProgram f order) bs=
      (List.finRange f.length).map (fun j => clauseState j (seen f[j.val] order 0 bs)) :=
  clause_run f order 0 _ bs

theorem clause_universal (f : Formula) (order : List Nat) (bs : Bits) :
    universal (clauseProgram f order) bs=true ↔
      ∀ c∈f, seen c order 0 bs=true := by
  unfold universal
  rw [clause_reachable]
  simp only [List.all_eq_true,List.mem_map]
  constructor
  · intro h c hc
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hc
    let index : Fin f.length := ⟨j,hj⟩
    have q := h (clauseState index (seen f[index.val] order 0 bs))
      ⟨index,List.mem_finRange index,rfl⟩
    change clauseFlag (clauseState index (seen f[index.val] order 0 bs))=true at q
    rw [flag_state] at q
    dsimp [index] at q
    exact eq ▸ q
  · rintro h s ⟨j,_,rfl⟩
    change clauseFlag (clauseState j (seen f[j.val] order 0 bs))=true
    rw [flag_state]
    exact h _ (List.getElem_mem _)

theorem seen_map (c : Clause) (pre rem : List Nat) (a : Nat → Bool) :
    seen c (pre++rem) pre.length (rem.map a)=
      rem.any (fun j => hitAt c j (a j)) := by
  induction rem generalizing pre with
  | nil => rfl
  | cons j js ih =>
    have bit : (pre++j::js)[pre.length]?=some j := by
      rw [List.getElem?_append_right (by omega)]
      simp
    have eq : pre++j::js=(pre++[j])++js := by simp
    have len : pre.length+1=(pre++[j]).length := by simp
    simp only [List.map_cons,seen,List.any_cons,readHit,bit]
    rw [eq,len,ih]

def Covers (f : Formula) (order : List Nat) : Prop :=
  ∀ c∈f, ∀ l∈c, l.index∈order

theorem seen_clause {f : Formula} {order : List Nat} {c : Clause}
    (cover : Covers f order) (hc : c∈f) (a : Nat → Bool) :
    seen c order 0 (order.map a)=true ↔ holds a c := by
  have eq := seen_map c [] order a
  change seen c order 0 (order.map a)=_ at eq
  rw [eq]
  simp only [List.any_eq_true,hitAt,Bool.and_eq_true,beq_iff_eq,holds]
  constructor
  · rintro ⟨j,_,l,hl,idx,sign⟩
    exact ⟨l,hl,idx.symm ▸ sign.symm⟩
  · rintro ⟨l,hl,yes⟩
    exact ⟨l.index,cover c hc l hl,l,hl,rfl,yes.symm⟩

theorem clause_assignment {f : Formula} {order : List Nat}
    (cover : Covers f order) (a : Nat → Bool) :
    universal (clauseProgram f order) (order.map a)=true ↔ satisfies a f := by
  rw [clause_universal]
  exact forall_congr' (fun c => forall_congr' (fun hc => seen_clause cover hc a))

def NonemptyAt {w : Nat} (p : Program w) (n : Nat) : Prop :=
  ∃ bs : Bits, bs.length=n ∧ universal p bs=true

theorem nonempty_cnf {f : Formula} {order : List Nat}
    (cover : Covers f order) (nd : order.Nodup) :
    NonemptyAt (clauseProgram f order) order.length ↔ Satisfiable f := by
  constructor
  · rintro ⟨bs,len,h⟩
    let a := InterfaceTable.decode order bs
    have eq : order.map a=bs := encode_decode nd len
    exact ⟨a,(clause_assignment cover a).mp (eq.symm ▸ h)⟩
  · rintro ⟨a,h⟩
    exact ⟨order.map a,by simp,(clause_assignment cover a).mpr h⟩

theorem grid_program_exact (n : Nat) (order : List Nat) (valid : Grid.Order n order)
    (a : Nat → Bool) :
    universal (clauseProgram (graphFormula (Grid.edges n)) order) (order.map a)=true ↔
      satisfies a (graphFormula (Grid.edges n)) := by
  apply clause_assignment
  intro c hc l hl
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  have bound := Grid.edge_endpoints he
  simp at hl
  apply (valid.2 _).mpr
  rcases hl with rfl | rfl
  · exact bound.1
  · exact bound.2

end PvsNP.CNF.DecisionDiagram.Branching
