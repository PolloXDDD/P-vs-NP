import PvsNP.CutCapacity.Formula
import PvsNP.CNFParse

/-!
A cut may occur in a unary return, between literals, or between
clauses. Every prefix with an accepting continuation consists of
complete clauses, an open list of complete literals, and at most
one literal fragment. The latter needs only two bounded integers
and the sign, even for an arbitrarily long continuation.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF

theorem take_clause (c : Clause) (m : Nat) (lt : m < (clauseCode c).length) :
    ∃ (d : Clause) (l : Literal) (i : Nat), i ≤ m ∧
      (clauseCode c).take m = d.flatMap litCode ++ (litCode l).take i := by
  induction c generalizing m with
  | nil =>
    have e : m = 0 := by change m < 1 at lt; omega
    exact ⟨[],⟨0,false⟩,0,by omega,by simp [e]⟩
  | cons a c ih =>
    have e : clauseCode (a::c) = litCode a ++ clauseCode c := by
      simp [clauseCode,List.append_assoc]
    rw [e,List.length_append] at lt
    rw [e]
    by_cases h : m ≤ (litCode a).length
    · exact ⟨[],a,m,Nat.le_refl _,List.take_append_of_le_length h⟩
    · obtain ⟨d,l,i,b,eq⟩ := ih (m-(litCode a).length) (by omega)
      refine ⟨a::d,l,i,by omega,?_⟩
      rw [List.take_append,List.take_of_length_le (by omega),eq,List.flatMap_cons,
        List.append_assoc]

theorem take_formula (f : Formula) (m : Nat) :
    ∃ (g : Formula) (c : Clause) (l : Literal) (i : Nat), i ≤ m ∧
      (formulaCode f).take m = formulaCode g ++ c.flatMap litCode ++ (litCode l).take i := by
  induction f generalizing m with
  | nil => exact ⟨[],[],⟨0,false⟩,0,by omega,by simp [formulaCode]⟩
  | cons a f ih =>
    change ∃ (g : Formula) (c : Clause) (l : Literal) (i : Nat), i ≤ m ∧ (clauseCode a ++ formulaCode f).take m =
      formulaCode g ++ c.flatMap litCode ++ (litCode l).take i
    by_cases short : m < (clauseCode a).length
    · obtain ⟨c,l,i,b,e⟩ := take_clause a m short
      exact ⟨[],c,l,i,b,by rw [List.take_append_of_le_length (Nat.le_of_lt short),e]; rfl⟩
    · obtain ⟨g,c,l,i,b,e⟩ := ih (m-(clauseCode a).length)
      refine ⟨a::g,c,l,i,by omega,?_⟩
      rw [List.take_append,List.take_of_length_le (by omega),e]
      simp [formulaCode,List.append_assoc]

theorem fragment (l : Literal) {i n : Nat} (bound : i ≤ n) :
    (litCode l).take i = (litCode ⟨min n l.index,l.positive⟩).take i := by
  by_cases h : l.index ≤ n
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega)]
    have first (a : Nat) (b : Bool) (ha : n ≤ a) :
        (litCode ⟨a,b⟩).take i = ([true,b] ++ List.replicate i true).take i := by
      simp only [litCode,List.append_assoc]
      rw [List.take_append,List.take_append (l₂ := List.replicate i true)]
      simp only [List.length_cons,List.length_nil]
      rw [List.take_append_of_le_length (by rw [List.length_replicate]; omega),
        List.take_replicate,List.take_replicate,Nat.min_eq_left (by omega : i-2 ≤ a),
        Nat.min_eq_left (by omega : i-2 ≤ i)]
    exact (first l.index l.positive (by omega)).trans (first _ _ (Nat.le_refl n)).symm

structure Frame (n : Nat) where
  done : Formula
  current : Clause
  next : Literal
  seen : Nat
  small : next.index ≤ n
  bound : seen ≤ n

def Frame.text {n : Nat} (s : Frame n) :=
  formulaCode s.done ++ s.current.flatMap litCode ++ (litCode s.next).take s.seen

def Live (x : Bits) : Prop := ∃ y, LanguageOfCNF (x ++ y)

theorem decompose {x : Bits} {n : Nat} (len : x.length ≤ n) (live : Live x) :
    ∃ s : Frame n, x = s.text := by
  obtain ⟨y,hy⟩ := live
  obtain ⟨f,eq,_⟩ := (language_exact _).mp hy
  obtain ⟨g,c,l,i,b,e⟩ := take_formula f x.length
  have le := Nat.le_trans b len
  rw [←eq,List.take_left,fragment l le] at e
  exact ⟨⟨g,c,⟨min n l.index,l.positive⟩,i,Nat.min_le_left ..,le⟩,e⟩

/-- The certificate bound can be recovered from canonicality. This
    permits comparison of prefixes even at different lengths. -/
theorem language_scan (x : Bits) :
    LanguageOfCNF x ↔ ∃ w, scan w (.boundary .fresh) 0 x = true := by
  constructor
  · rintro ⟨w,_,yes⟩
    exact ⟨w,yes⟩
  · rintro ⟨w,yes⟩
    obtain ⟨f,rfl⟩ := accepted_is_canonical w x yes
    rw [scan_formula] at yes
    exact (language_iff_sat f).mpr (check_sound yes)

end PvsNP.CutCapacity
