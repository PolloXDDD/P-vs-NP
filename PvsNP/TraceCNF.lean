import PvsNP.StepCNF

/-! Assemble local transition formulas into an entire finite trace. -/
set_option autoImplicit false
namespace PvsNP.TraceCNF
open CNF
open CircuitCNF (Assignment Model model_append)
open Window (Coord Row Snapshot tick Path)
open RowCNF (Matches bitAt Slot rowBase)
open TapeCNF (TapeMatches)
open StepCNF (slots stepFormula step_correct)

def fixedSnapshot {q B : Nat} (base : Nat) (s : Snapshot q B) : Formula :=
  (slots q B).map (fun z => [⟨RowCNF.id base z,bitAt s z⟩])

theorem fixedSnapshot_correct {q B base : Nat} {a : Assignment} {s t : Snapshot q B}
    (ht : Matches a base t) : Model a (fixedSnapshot base s) ↔ t=s := by
  constructor
  · intro h
    apply RowCNF.matches_unique ht
    intro z
    have hc : [⟨RowCNF.id base z,bitAt s z⟩] ∈ fixedSnapshot base s :=
      List.mem_map.mpr ⟨z,StepCNF.mem_slots z,rfl⟩
    simpa using h _ hc
  · rintro rfl c hc
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨⟨RowCNF.id base z,bitAt t z⟩,by simp,ht z⟩

def acceptFormula (q B base : Nat) : Formula :=
  [[⟨RowCNF.id base (.result (RowCNF.symbolIndex (some true)) : Slot q B),true⟩]]

theorem accept_correct {q B base : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a base s) : Model a (acceptFormula q B base) ↔ s.result=some true := by
  have h := StepCNF.positive_correct hs (.result (RowCNF.symbolIndex (some true)))
  change (a (RowCNF.id base (.result (RowCNF.symbolIndex (some true)) : Slot q B))=true ↔
    bitAt s (.result (RowCNF.symbolIndex (some true))) = true) at h
  simp only [acceptFormula,Clauses.model_single,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_left,Clauses.Holds]
  rw [h]
  simp only [bitAt,decide_eq_true_eq]
  exact ⟨fun h => (StepCNF.symbolIndex_inj h).symm,fun h => congrArg RowCNF.symbolIndex h.symm⟩

def rowsFormula (q B T start : Nat) : Formula :=
  (List.finRange (T+1)).flatMap (fun i => RowCNF.rowFormula q B (rowBase q B start i.val))

def edgesFormula (m : Machine) (B T start xb wb : Nat) : Formula :=
  (List.finRange T).flatMap (fun i =>
    stepFormula m B (rowBase m.q B start i.val) (rowBase m.q B start (i.val+1)) xb wb)

def traceFormula (m : Machine) (B T start xb wb : Nat) : Formula :=
  rowsFormula m.q B T start ++ edgesFormula m B T start xb wb ++
    fixedSnapshot (rowBase m.q B start 0) ⟨Window.initial m B,none⟩ ++
    acceptFormula m.q B (rowBase m.q B start T)

/-- Indexed adjacency is convenient for the executable formula. -/
def Chain (m : Machine) {B T : Nat} (x w : Row B)
    (rows : Fin (T+1) → Snapshot m.q B) : Prop :=
  ∀ i : Fin T, tick m x w (rows i.castSucc) = some (rows i.succ)

theorem traceFormula_correct (m : Machine) {B T start xb wb : Nat} {a : Assignment}
    {x w : Row B} (hx : TapeMatches a xb x) (hw : TapeMatches a wb w) :
    Model a (traceFormula m B T start xb wb) ↔
      ∃ rows : Fin (T+1) → Snapshot m.q B,
        (∀ i, Matches a (rowBase m.q B start i.val) (rows i)) ∧
        Chain m x w rows ∧ rows 0 = ⟨Window.initial m B,none⟩ ∧
        (rows (Fin.last T)).result=some true := by
  simp only [traceFormula,model_append,rowsFormula,edgesFormula,Clauses.model_flatMap]
  constructor
  · rintro ⟨⟨⟨hr,he⟩,hi⟩,hf⟩
    classical
    have choose (i : Fin (T+1)) := (RowCNF.row_correct _ _ _ _).mp (hr i (by simp))
    let rows : Fin (T+1) → Snapshot m.q B := fun i => Classical.choose (choose i)
    have matchRow (i : Fin (T+1)) : Matches a (rowBase m.q B start i.val) (rows i) :=
      Classical.choose_spec (choose i)
    refine ⟨rows,matchRow,?_,?_,?_⟩
    · intro i
      exact (step_correct m (matchRow i.castSucc) (matchRow i.succ) hx hw).mp (he i (by simp))
    · exact (fixedSnapshot_correct (matchRow 0)).mp hi
    · exact (accept_correct (matchRow (Fin.last T))).mp hf
  · rintro ⟨rows,hm,hchain,hi,hf⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i _
      exact (RowCNF.row_correct _ _ _ _).mpr ⟨rows i,hm i⟩
    · intro i _
      exact (step_correct m (hm i.castSucc) (hm i.succ) hx hw).mpr (hchain i)
    · exact (fixedSnapshot_correct (hm 0)).mpr hi
    · exact (accept_correct (hm (Fin.last T))).mpr hf

/-- The indexed condition is equivalent to adjacency in the list trace. -/
theorem path_iff_adjacent (m : Machine) {B : Nat} (x w : Row B) (tr : List (Snapshot m.q B)) :
    Path m x w tr ↔ ∀ (i : Nat) (h : i+1 < tr.length),
      tick m x w tr[i] = some tr[i+1] := by
  induction tr with
  | nil => simp [Path]
  | cons s rest ih =>
    cases rest with
    | nil =>
      constructor
      · intro _ i h; simp at h
      · intro _; exact True.intro
    | cons t rest =>
      rw [Path]
      constructor
      · rintro ⟨step,tail⟩ i hi
        cases i with
        | zero => exact step
        | succ i =>
          exact ih.mp tail i (by simp at hi ⊢; omega)
      · intro h
        refine ⟨h 0 (by simp),ih.mpr ?_⟩
        intro i hi
        exact h (i+1) (by simp at hi ⊢; omega)

theorem chain_ofFn (m : Machine) {B T : Nat} (x w : Row B)
    (rows : Fin (T+1) → Snapshot m.q B) :
    Chain m x w rows ↔ Path m x w (List.ofFn rows) := by
  rw [path_iff_adjacent]
  constructor
  · intro h i hi
    have lt : i<T := by simpa using hi
    simpa only [List.getElem_ofFn,Fin.castSucc,Fin.castLE,Fin.castAdd,Fin.succ] using h ⟨i,lt⟩
  · intro h i
    have lt : i.val+1 < (List.ofFn rows).length := by simp
    simpa only [List.getElem_ofFn,Fin.castSucc,Fin.castLE,Fin.castAdd,Fin.succ] using h i.val lt

theorem ofFn_head {α : Type} {T : Nat} (rows : Fin (T+1) → α) :
    (List.ofFn rows).head? = some (rows 0) := by
  rw [List.head?_eq_getElem?,List.getElem?_ofFn]
  rfl

theorem ofFn_last {α : Type} {T : Nat} (rows : Fin (T+1) → α) :
    (List.ofFn rows).getLast? = some (rows (Fin.last T)) := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_ofFn,Nat.add_sub_cancel,List.getElem?_ofFn]
  rw [dite_eq_left (by omega : T<T+1)]
  rfl

/-- Indexed local rows have exactly the same accepting semantics as the
    original machine, even for T=0. -/
theorem accepts_iff_chain (m : Machine) (x w : Bits) (T : Nat) :
    m.eval x w T=some true ↔
      ∃ rows : Fin (T+1) → Snapshot m.q T,
        Chain m (Window.cut (load x)) (Window.cut (load w)) rows ∧
        rows 0=⟨Window.initial m T,none⟩ ∧ (rows (Fin.last T)).result=some true := by
  rw [Window.accepts_iff_path]
  constructor
  · rintro ⟨tr,last,head,len,path,hl,ha⟩
    let rows : Fin (T+1) → Snapshot m.q T := fun i => tr[i.val]'(by have := i.isLt; omega)
    have eq : List.ofFn rows=tr := by
      apply List.ext_getElem (by simp [len])
      intro i hi hj
      rw [List.getElem_ofFn]
    refine ⟨rows,(chain_ofFn m _ _ _).mpr (eq ▸ path),?_,?_⟩
    · rw [←eq,ofFn_head] at head
      exact Option.some.inj head
    · rw [←eq,ofFn_last] at hl
      rw [Option.some.inj hl,ha]
  · rintro ⟨rows,h,hi,ha⟩
    exact ⟨List.ofFn rows,rows (Fin.last T),by rw [ofFn_head,hi],by simp,
      (chain_ofFn m _ _ _).mp h,ofFn_last rows,ha⟩

theorem trace_sound (m : Machine) (x w : Bits) (T start xb wb : Nat) (a : Assignment)
    (hx : TapeMatches a xb (Window.cut (B:=T) (load x)))
    (hw : TapeMatches a wb (Window.cut (B:=T) (load w)))
    (h : Model a (traceFormula m T T start xb wb)) :
    m.eval x w T=some true := by
  obtain ⟨rows,_,chain,init,fin⟩ := (traceFormula_correct m hx hw).mp h
  exact (accepts_iff_chain m x w T).mpr ⟨rows,chain,init,fin⟩

/-- Completeness extends the read-only tape assignment without altering it. -/
theorem trace_complete (m : Machine) (x w : Bits) (T start xb wb : Nat) (a : Assignment)
    (hx : TapeMatches a xb (Window.cut (B:=T) (load x)))
    (hw : TapeMatches a wb (Window.cut (B:=T) (load w)))
    (sx : xb+TapeCNF.tapeWidth T ≤ start) (sw : wb+TapeCNF.tapeWidth T ≤ start)
    (h : m.eval x w T=some true) :
    ∃ b : Assignment, (∀ i, i < start → b i=a i) ∧
      TapeMatches b xb (Window.cut (B:=T) (load x)) ∧
      TapeMatches b wb (Window.cut (B:=T) (load w)) ∧
      Model b (traceFormula m T T start xb wb) := by
  obtain ⟨rows,chain,hi,hf⟩ := (accepts_iff_chain m x w T).mp h
  let b := RowCNF.encodeTable start rows a
  have prefixBits (i : Nat) (hi : i < start) : b i=a i :=
    RowCNF.table_prefix start rows a i hi
  have hx' : TapeMatches b xb (Window.cut (B:=T) (load x)) := by
    intro i z
    rw [prefixBits _ (Nat.lt_of_lt_of_le (TapeCNF.tapeId_bounds xb i z).2 sx)]
    exact hx i z
  have hw' : TapeMatches b wb (Window.cut (B:=T) (load w)) := by
    intro i z
    rw [prefixBits _ (Nat.lt_of_lt_of_le (TapeCNF.tapeId_bounds wb i z).2 sw)]
    exact hw i z
  exact ⟨b,prefixBits,hx',hw',(traceFormula_correct m hx' hw').mpr
    ⟨rows,RowCNF.table_matches start rows a,chain,hi,hf⟩⟩

theorem fixedSnapshot_length {q B : Nat} (base : Nat) (s : Snapshot q B) :
    (fixedSnapshot base s).length = RowCNF.width q B := by
  simp [fixedSnapshot,StepCNF.slots_length]

theorem rows_clause_count (q B T start : Nat) :
    (rowsFormula q B T start).length =
      (T+1)*(q*q+3*(RowCNF.W B)*(RowCNF.W B)+10*RowCNF.W B+14) := by
  unfold rowsFormula
  rw [StepCNF.flatMap_length_const _ _ _ (fun _ _ => RowCNF.row_clause_count _ _ _),
    List.length_finRange]

theorem edges_clause_bound (m : Machine) (B T start xb wb : Nat) :
    (edgesFormula m B T start xb wb).length ≤
      T*(StepCNF.caseCount m.q B*(2*RowCNF.width m.q B)) := by
  unfold edgesFormula
  have h := StepCNF.flatMap_length_le (List.finRange T)
    (fun i => stepFormula m B (rowBase m.q B start i.val) (rowBase m.q B start (i.val+1)) xb wb)
    (StepCNF.caseCount m.q B*(2*RowCNF.width m.q B))
    (fun i _ => StepCNF.step_clause_bound _ _ _ _ _ _)
  rwa [List.length_finRange] at h

def traceClauseBound (q B T : Nat) : Nat :=
  (T+1)*(q*q+3*(RowCNF.W B)*(RowCNF.W B)+10*RowCNF.W B+14) +
  T*(StepCNF.caseCount q B*(2*RowCNF.width q B)) + RowCNF.width q B+1

theorem trace_clause_bound (m : Machine) (B T start xb wb : Nat) :
    (traceFormula m B T start xb wb).length ≤ traceClauseBound m.q B T := by
  have h := edges_clause_bound m B T start xb wb
  simp only [traceFormula,List.length_append,rows_clause_count,fixedSnapshot_length,
    acceptFormula,List.length_cons,List.length_nil,traceClauseBound]
  omega

theorem flatMap_literals_le {α : Type} (ls : List α) (f : α → Formula) (n : Nat)
    (h : ∀ x ∈ ls, literalCount (f x) ≤ n) :
    literalCount (ls.flatMap f) ≤ ls.length*n := by
  induction ls with
  | nil => simp [literalCount]
  | cons x ls ih =>
    have hx := h x (by simp)
    have hy := ih (fun x hx => h x (by simp [hx]))
    simp only [literalCount,List.flatMap_cons,List.flatten_append,List.length_append,
      List.length_cons,Nat.succ_mul] at *
    omega

theorem rows_literal_bound (q B T start : Nat) :
    literalCount (rowsFormula q B T start) ≤
      (T+1)*(q+2*q*q+6*(RowCNF.W B)*(RowCNF.W B)+24*RowCNF.W B+21) := by
  have h := flatMap_literals_le (List.finRange (T+1))
    (fun i => RowCNF.rowFormula q B (rowBase q B start i.val))
    (q+2*q*q+6*(RowCNF.W B)*(RowCNF.W B)+24*RowCNF.W B+21)
    (fun i _ => Nat.le_of_eq (RowCNF.row_literal_count _ _ _))
  simpa only [rowsFormula,List.length_finRange] using h

theorem edges_literal_bound (m : Machine) (B T start xb wb : Nat) :
    literalCount (edgesFormula m B T start xb wb) ≤
      T*(10*(StepCNF.caseCount m.q B*(2*RowCNF.width m.q B))) := by
  have h := flatMap_literals_le (List.finRange T)
    (fun i => stepFormula m B (rowBase m.q B start i.val) (rowBase m.q B start (i.val+1)) xb wb)
    (10*(StepCNF.caseCount m.q B*(2*RowCNF.width m.q B)))
    (fun _ _ => StepCNF.step_literal_bound _ _ _ _ _ _)
  simpa only [edgesFormula,List.length_finRange] using h

theorem fixedSnapshot_literals {q B : Nat} (base : Nat) (s : Snapshot q B) :
    literalCount (fixedSnapshot base s) = RowCNF.width q B := by
  have aux (ls : List (Slot q B)) : literalCount (ls.map (fun z => [⟨RowCNF.id base z,bitAt s z⟩])) = ls.length := by
    induction ls with
    | nil => rfl
    | cons z ls ih => simp [literalCount] at *; omega
  exact (aux (slots q B)).trans (StepCNF.slots_length q B)

def traceLiteralBound (q B T : Nat) : Nat :=
  (T+1)*(q+2*q*q+6*(RowCNF.W B)*(RowCNF.W B)+24*RowCNF.W B+21) +
  T*(10*(StepCNF.caseCount q B*(2*RowCNF.width q B))) + RowCNF.width q B+1

theorem trace_literal_bound (m : Machine) (B T start xb wb : Nat) :
    literalCount (traceFormula m B T start xb wb) ≤ traceLiteralBound m.q B T := by
  have hr := rows_literal_bound m.q B T start
  have he := edges_literal_bound m B T start xb wb
  have hf := fixedSnapshot_literals (rowBase m.q B start 0) (⟨Window.initial m B,none⟩ : Snapshot m.q B)
  unfold literalCount at *
  simp only [traceFormula,List.flatten_append,List.length_append,hf,acceptFormula,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,List.length_nil,traceLiteralBound]
  omega

end PvsNP.TraceCNF
