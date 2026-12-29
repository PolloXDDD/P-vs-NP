import PvsNP.TraceCNF
import PvsNP.CNFRename

/-!
Complete bounded acceptance encoding: unknown true binary certificates,
fixed input, every real transition, and an accepting final state.
No oracle, unbounded gate, or entire assignment enumeration is used by
the executable formula constructor.
-/
set_option autoImplicit false
namespace PvsNP.ComputeCNF
open CNF
open CircuitCNF (Assignment Model model_append)
open Window (cut Coord Row)
open RowCNF (W)
open TapeCNF
open TraceCNF

def cap (b T : Nat) := min b (T+1)
def certBase (T : Nat) := tapeWidth T
def lenBase (T : Nat) := 2*tapeWidth T
def start (b T : Nat) := lenBase T+cap b T+1

/-- All read-only and time-row variables have disjoint contiguous ranges. -/
def compile (m : Machine) (x : Bits) (b T : Nat) : Formula :=
  tapeFormula T 0 ++ fixed 0 (cut (B:=T) (load x)) ++
  tapeFormula T (certBase T) ++
  boundedLength T (certBase T) (lenBase T) (cap b T) ++
  traceFormula m T T (start b T) 0 (certBase T)

theorem compile_sound (m : Machine) (x : Bits) (b T : Nat)
    (h : Satisfiable (compile m x b T)) :
    ∃ w : Bits, w.length ≤ b ∧ m.eval x w T=some true := by
  obtain ⟨a,h⟩ := h
  change Model a (compile m x b T) at h
  simp only [compile,model_append] at h
  obtain ⟨⟨⟨⟨ix,fx⟩,cw⟩,bl⟩,tr⟩ := h
  obtain ⟨tx,hx⟩ := (tape_correct _ _ _).mp ix
  obtain ⟨tw,hw⟩ := (tape_correct _ _ _).mp cw
  have xeq : tx = cut (load x) := (fixed_correct hx).mp fx
  have hc : cap b T ≤ T+1 := Nat.min_le_right _ _
  obtain ⟨w,len,weq⟩ := boundedLength_exists hw hc bl
  rw [xeq] at hx
  rw [←weq] at hw
  exact ⟨w,Nat.le_trans len (Nat.min_le_left _ _),trace_sound m x w T _ _ _ a hx hw tr⟩

theorem compile_complete (m : Machine) (x : Bits) (b T : Nat)
    (h : ∃ w : Bits, w.length ≤ b ∧ m.eval x w T=some true) :
    Satisfiable (compile m x b T) := by
  obtain ⟨w,wlen,accept⟩ := (Window.bounded_cert_iff m x b T).mp h
  let l : Fin (cap b T+1) := ⟨w.length,by change w.length < min b (T+1)+1; omega⟩
  let a0 : Assignment := fun i => decide (i=lenBase T+w.length)
  let a1 := encodeTape (certBase T) (cut (B:=T) (load w)) a0
  let a2 := encodeTape 0 (cut (B:=T) (load x)) a1
  have layout1 : certBase T+tapeWidth T = lenBase T := by simp [certBase,lenBase]; omega
  have layout2 : 0+tapeWidth T = certBase T := by simp [certBase]
  have prefixRoom : lenBase T ≤ start b T := by unfold start; omega
  have roomX : 0+tapeWidth T ≤ start b T := by
    rw [layout2]; unfold certBase lenBase at *; omega
  have roomW : certBase T+tapeWidth T ≤ start b T := by rw [layout1]; exact prefixRoom
  have hx : TapeMatches a2 0 (cut (B:=T) (load x)) := encodeTape_matches _ _ _
  have hw1 : TapeMatches a1 (certBase T) (cut (B:=T) (load w)) := encodeTape_matches _ _ _
  have hw : TapeMatches a2 (certBase T) (cut (B:=T) (load w)) := by
    intro i s
    have lb := (tapeId_bounds (certBase T) i s).1
    change a2 (tapeId (certBase T) i s) = _
    rw [show a2 (tapeId (certBase T) i s) = a1 (tapeId (certBase T) i s) from
      encodeTape_outside 0 _ _ _ (Or.inr (by omega))]
    exact hw1 i s
  obtain ⟨a,preserve,hx',hw',trace⟩ := trace_complete m x w T (start b T) 0
    (certBase T) a2 hx hw roomX roomW accept
  have sel : Clauses.Selected a (lengthId (cap:=cap b T) (lenBase T)) l := by
    intro j
    let v := lengthId (lenBase T) j
    have lo : lenBase T ≤ v := by simp [v,lengthId]
    have hi : v < start b T := by
      unfold v lengthId start
      have h := j.isLt
      omega
    change a v = decide (j=l)
    rw [preserve v hi]
    have e2 : a2 v = a1 v := encodeTape_outside 0 _ _ _ (Or.inr (by omega))
    have e1 : a1 v = a0 v := encodeTape_outside (certBase T) _ _ _ (Or.inr (by omega))
    rw [e2,e1]
    simp only [a0,v,lengthId, Nat.add_left_cancel_iff]
    have eq : j.val=w.length ↔ j=l := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp [eq]
  have shape : LengthShape (cut (B:=T) (load w)) l.val := cut_shape w
  refine ⟨a,?_⟩
  change Model a (compile m x b T)
  simp only [compile,model_append]
  exact ⟨⟨⟨⟨(tape_correct _ _ _).mpr ⟨_,hx'⟩,(fixed_correct hx').mpr rfl⟩,
    (tape_correct _ _ _).mpr ⟨_,hw'⟩⟩,
    (boundedLength_correct hw').mpr ⟨l,sel,shape⟩⟩,trace⟩

/-- The executable formula is satisfiable iff the original machine accepts
    some actual certificate of the requested bounded length and time. -/
theorem compile_correct (m : Machine) (x : Bits) (b T : Nat) :
    Satisfiable (compile m x b T) ↔
      ∃ w : Bits, w.length ≤ b ∧ m.eval x w T=some true :=
  ⟨compile_sound m x b T,compile_complete m x b T⟩

def code (m : Machine) (x : Bits) (b T : Nat) : Bits :=
  denseCode (compile m x b T)

theorem code_correct (m : Machine) (x : Bits) (b T : Nat) :
    LanguageOfCNF (code m x b T) ↔
      ∃ w : Bits, w.length ≤ b ∧ m.eval x w T=some true :=
  (denseCode_correct _).trans (compile_correct _ _ _ _)

/-- For the original Verifies definition, a uniform per-input horizon
    can be obtained from its polynomial clock and certificate bound. -/
theorem uniform_acceptance {m : Machine} {p b : Bound} {L : Language}
    (v : Verifies m p b L) (x : Bits) :
    L x ↔ ∃ w : Bits, w.length ≤ b.atSize x.length ∧
      m.eval x w (p.atSize (x.length+b.atSize x.length)) = some true := by
  rw [v.2 x]
  constructor
  · rintro ⟨w,len,h⟩
    exact ⟨w,len,m.run_mono x w (p.mono (by omega)) _ _ h⟩
  · rintro ⟨w,len,h⟩
    obtain ⟨a,ha⟩ := v.1 x w
    have hb := m.run_mono x w (p.mono (by omega : x.length+w.length ≤ x.length+b.atSize x.length)) _ _ ha
    exact ⟨w,len,ha.trans (congrArg some (Option.some.inj (hb.symm.trans h)))⟩

def verifierCode (m : Machine) (p b : Bound) (x : Bits) : Bits :=
  code m x (b.atSize x.length) (p.atSize (x.length+b.atSize x.length))

theorem verifierCode_correct {m : Machine} {p b : Bound} {L : Language}
    (v : Verifies m p b L) (x : Bits) :
    LanguageOfCNF (verifierCode m p b x) ↔ L x :=
  (code_correct _ _ _ _).trans (uniform_acceptance v x).symm

theorem unitMap_literals {α : Type} (ls : List α) (f : α → Literal) :
    literalCount (ls.map (fun i => [f i])) = ls.length := by
  induction ls with
  | nil => rfl
  | cons i ls ih => simp [literalCount] at *; omega

theorem tape_literals_bound (B base : Nat) :
    literalCount (tapeFormula B base) ≤ 21*W B := by
  have h := flatMap_literals_le (List.finRange (W B)) (fun i => Clauses.oneHot (tapeId base i)) 21
    (fun i _ => by rw [Clauses.oneHot_literals]; decide)
  simpa only [tapeFormula,List.length_finRange,Nat.mul_comm] using h

theorem fixed_literals {B : Nat} (base : Nat) (t : Row B) :
    literalCount (fixed base t) = W B := by
  unfold fixed
  rw [unitMap_literals,List.length_finRange]

theorem length_literals (B base ell : Nat) :
    literalCount (lengthFormula B base ell) = W B := by
  unfold lengthFormula
  rw [unitMap_literals,List.length_finRange]

theorem boundedLength_literals (B wb lb c : Nat) :
    literalCount (boundedLength B wb lb c) ≤
      (c+1)+2*(c+1)*(c+1)+(c+1)*(2*W B) := by
  have h := flatMap_literals_le (List.finRange (c+1))
    (fun l => Clauses.guardFormula [⟨lengthId lb l,true⟩] (lengthFormula B wb l.val)) (2*W B)
    (fun l _ => by rw [Clauses.guardFormula_literals,length_literals,lengthFormula_clauses]; simp; omega)
  have h2 := Clauses.oneHot_literals (lengthId (cap:=c) lb)
  unfold literalCount at *
  simp only [boundedLength,List.flatten_append,List.length_append,h2]
  rw [List.length_finRange] at h
  omega

/-- Concrete bounds in q and T, independent even of the certificate bound b
    because the unknown certificate can be truncated to T+1 bits. -/
def clauseBound (q T : Nat) : Nat :=
  21*W T + (T+2)*(T+2)+1+(T+2)*W T + traceClauseBound q T T

def literalBound (q T : Nat) : Nat :=
  43*W T + (T+2)+2*(T+2)*(T+2)+(T+2)*(2*W T) + traceLiteralBound q T T

theorem compile_clause_bound (m : Machine) (x : Bits) (b T : Nat) :
    (compile m x b T).length ≤ clauseBound m.q T := by
  have h := trace_clause_bound m T T (start b T) 0 (certBase T)
  have hc : cap b T+1 ≤ T+2 := by have := Nat.min_le_right b (T+1); unfold cap; omega
  have hp := Nat.mul_le_mul hc hc
  have ht := Nat.mul_le_mul_right (W T) hc
  simp only [compile,List.length_append,tapeFormula_clauses,fixed,List.length_map,
    List.length_finRange,boundedLength_clauses,clauseBound]
  omega

theorem compile_literal_bound (m : Machine) (x : Bits) (b T : Nat) :
    literalCount (compile m x b T) ≤ literalBound m.q T := by
  have hx := tape_literals_bound T 0
  have hw := tape_literals_bound T (certBase T)
  have hl := boundedLength_literals T (certBase T) (lenBase T) (cap b T)
  have hf := fixed_literals 0 (cut (B:=T) (load x))
  have ht := trace_literal_bound m T T (start b T) 0 (certBase T)
  have hc : cap b T+1 ≤ T+2 := by have := Nat.min_le_right b (T+1); unfold cap; omega
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hc
  have hm := Nat.mul_le_mul_right (2*W T) hc
  unfold literalCount at *
  simp only [compile,List.flatten_append,List.length_append,hf,literalBound]
  omega

def codeSize (q T : Nat) : Nat :=
  (2*literalBound q T+4)*literalBound q T+clauseBound q T

theorem code_size_bound (m : Machine) (x : Bits) (b T : Nat) :
    (code m x b T).length ≤ codeSize m.q T := by
  have hl := compile_literal_bound m x b T
  have hc := compile_clause_bound m x b T
  have hd := denseCode_size (compile m x b T)
  have h := Nat.mul_le_mul
    (show 2*literalCount (compile m x b T)+4 ≤ 2*literalBound m.q T+4 by omega) hl
  unfold codeSize code
  omega

/-- Executable assignment for a known trace, used for end-to-end checks.
    This evaluates a supplied certificate, not a search for a certificate. -/
private def tapeOnes (T base : Nat) (t : Row T) : List Nat :=
  (List.finRange (W T)).map (fun i => tapeId base i (RowCNF.symbolIndex (t i)))

private def rowOnes {q T : Nat} (base : Nat) (s : Window.Snapshot q T) : List Nat :=
  (StepCNF.slots q T).filterMap fun z =>
    if RowCNF.bitAt s z then some (RowCNF.id base z) else none

private def traceOnes {q T : Nat} (base time : Nat) :
    List (Window.Snapshot q T) → List Nat
  | [] => []
  | s::rest => rowOnes (RowCNF.rowBase q T base time) s ++ traceOnes base (time+1) rest

private def knownAssignment (m : Machine) (x w : Bits) (b T : Nat) : Assignment :=
  let tx := cut (B:=T) (load x)
  let tw := cut (B:=T) (load w)
  let tr := (Window.trace m tx tw T ⟨Window.initial m T,none⟩).getD []
  let ones := tapeOnes T 0 tx ++ tapeOnes T (certBase T) tw ++
    [lenBase T+w.length] ++ traceOnes (start b T) 0 tr
  fun i => ones.contains i

private def suppliedFirst : Machine where
  q := 1
  start := 0
  transition := fun _ _ w _ => .halt (w == some true)

private def testFormula (a : Assignment) (f : Formula) : Bool :=
  f.all (fun c => c.any (fun l => a l.index == l.positive))

#guard testFormula (knownAssignment suppliedFirst [] [true] 1 1)
  (compile suppliedFirst [] 1 1)
#guard !testFormula (knownAssignment suppliedFirst [] [false] 1 1)
  (compile suppliedFirst [] 1 1)
#guard !testFormula (knownAssignment suppliedFirst [] [] 1 1)
  (compile suppliedFirst [] 1 1)
#guard !testFormula (knownAssignment suppliedFirst [] [true] 0 1)
  (compile suppliedFirst [] 0 1)
#guard !testFormula (knownAssignment suppliedFirst [] [true] 1 0)
  (compile suppliedFirst [] 1 0)

end PvsNP.ComputeCNF
