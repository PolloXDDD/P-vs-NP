import PvsNP.Residual

/-! Witness extraction using only the decision interface of SAT.
The query transcript is explicit so the number and size of queries
can be bounded independently of the implementation of the oracle. -/
set_option autoImplicit false
namespace PvsNP.CNF.SelfReduction
open Residual (assignmentBound)

def CorrectOracle (oracle : Bits → Bool) : Prop :=
  ∀ f : Formula, oracle (formulaCode f)=true ↔ Satisfiable f

def falseQuery (f : Formula) (w : Bits) : Bits :=
  formulaCode (Residual.formula (w++[false]) f)

def chooseBit (oracle : Bits → Bool) (f : Formula) (w : Bits) : Bool :=
  !(oracle (falseQuery f w))

def grow (oracle : Bits → Bool) (f : Formula) : Nat → Bits → Bits × List Bits
  | 0,w => (w,[])
  | k+1,w =>
    let q := falseQuery f w
    let b := !(oracle q)
    let r := grow oracle f k (w++[b])
    (r.1,q::r.2)

theorem choose_sat {oracle : Bits → Bool} (ok : CorrectOracle oracle)
    (f : Formula) (w : Bits) (sat : Satisfiable (Residual.formula w f)) :
    Satisfiable (Residual.formula (w++[chooseBit oracle f w]) f) := by
  cases e : oracle (falseQuery f w) with
  | true =>
    have h := (ok (Residual.formula (w++[false]) f)).mp e
    simpa [chooseBit,e] using h
  | false =>
    rcases (Residual.sat_branch w f).mp sat with h | h
    · have bad := (ok (Residual.formula (w++[false]) f)).mpr h
      change oracle (falseQuery f w)=true at bad
      rw [e] at bad
      contradiction
    · simpa [chooseBit,e] using h

theorem grow_sat {oracle : Bits → Bool} (ok : CorrectOracle oracle)
    (f : Formula) (k : Nat) (w : Bits) (sat : Satisfiable (Residual.formula w f)) :
    Satisfiable (Residual.formula (grow oracle f k w).1 f) := by
  induction k generalizing w with
  | zero => exact sat
  | succ k ih =>
    change Satisfiable (Residual.formula (grow oracle f k (w++[chooseBit oracle f w])).1 f)
    exact ih _ (choose_sat ok f w sat)

theorem grow_length (oracle : Bits → Bool) (f : Formula) (k : Nat) (w : Bits) :
    (grow oracle f k w).1.length=w.length+k := by
  induction k generalizing w with
  | zero => simp [grow]
  | succ k ih =>
    simp only [grow,ih,List.length_append,List.length_cons,List.length_nil]
    omega

theorem grow_queries (oracle : Bits → Bool) (f : Formula) (k : Nat) (w : Bits) :
    (grow oracle f k w).2.length=k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [grow,ih]

theorem falseQuery_size (f : Formula) (w : Bits) :
    (falseQuery f w).length≤(formulaCode f).length :=
  Residual.formula_length_le _ _

theorem grow_query_size (oracle : Bits → Bool) (f : Formula) (k : Nat) (w : Bits) :
    ∀ q ∈ (grow oracle f k w).2, q.length≤(formulaCode f).length := by
  induction k generalizing w with
  | zero => simp [grow]
  | succ k ih =>
    intro q h
    simp only [grow,List.mem_cons] at h
    rcases h with rfl | h
    · exact falseQuery_size f w
    · exact ih _ _ h

def extract (oracle : Bits → Bool) (f : Formula) : Option Bits × List Bits :=
  let q := formulaCode f
  if oracle q then
    let r := grow oracle f (assignmentBound f) []
    (some r.1,q::r.2)
  else (none,[q])

theorem extract_success {oracle : Bits → Bool} (ok : CorrectOracle oracle)
    {f : Formula} (sat : Satisfiable f) :
    ∃ w, (extract oracle f).1=some w ∧
      w.length=assignmentBound f ∧ check w f=true := by
  have yes := (ok f).mpr sat
  let w := (grow oracle f (assignmentBound f) []).1
  have len : w.length=assignmentBound f := by simp [w,grow_length]
  have resid := grow_sat ok f (assignmentBound f) [] ((Residual.sat_empty f).mpr sat)
  exact ⟨w,by simp [extract,yes,w],len,Residual.full_prefix_check (Nat.le_of_eq len.symm) resid⟩

theorem extract_sound {oracle : Bits → Bool} (ok : CorrectOracle oracle)
    {f : Formula} {w : Bits} (h : (extract oracle f).1=some w) :
    w.length=assignmentBound f ∧ check w f=true := by
  cases e : oracle (formulaCode f) with
  | false => simp [extract,e] at h
  | true =>
    obtain ⟨v,eq,len,yes⟩ := extract_success ok ((ok f).mp e)
    have same : v=w := Option.some.inj (eq.symm.trans h)
    subst v
    exact ⟨len,yes⟩

theorem extract_none_iff {oracle : Bits → Bool} (ok : CorrectOracle oracle) (f : Formula) :
    (extract oracle f).1=none ↔ ¬ Satisfiable f := by
  cases e : oracle (formulaCode f) with
  | false =>
    have no : ¬ Satisfiable f := by
      intro h
      have yes := (ok f).mpr h
      rw [e] at yes
      contradiction
    simp [extract,e,no]
  | true =>
    have yes := (ok f).mp e
    simp [extract,e,yes]

theorem extract_query_count (oracle : Bits → Bool) (f : Formula) :
    (extract oracle f).2.length≤assignmentBound f+1 := by
  cases e : oracle (formulaCode f) <;> simp [extract,e,grow_queries]

theorem extract_sat_query_count {oracle : Bits → Bool} (ok : CorrectOracle oracle)
    {f : Formula} (sat : Satisfiable f) :
    (extract oracle f).2.length=assignmentBound f+1 := by
  simp [extract,(ok f).mpr sat,grow_queries,Nat.add_comm]

theorem extract_query_size (oracle : Bits → Bool) (f : Formula) :
    ∀ q ∈ (extract oracle f).2, q.length≤(formulaCode f).length := by
  cases e : oracle (formulaCode f) with
  | false => simp [extract,e]
  | true =>
    intro q h
    simp only [extract,e,ite_true,List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact grow_query_size oracle f _ [] q h

theorem sum_lengths_bound (qs : List Bits) (n : Nat)
    (h : ∀ q ∈ qs, q.length≤n) :
    (qs.map List.length).sum≤qs.length*n := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have lead := h q (by simp)
    have tail := ih (fun v hv => h v (by simp [hv]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem total_query_bits (oracle : Bits → Bool) (f : Formula) :
    ((extract oracle f).2.map List.length).sum≤(assignmentBound f+1)*(formulaCode f).length :=
  Nat.le_trans (sum_lengths_bound _ _ (extract_query_size oracle f))
    (Nat.mul_le_mul_right _ (extract_query_count oracle f))

/-- All theorems above apply to the actual canonical language rather
    than an oracle that is assumed correct only on some sample set. -/
theorem language_oracle {oracle : Bits → Bool}
    (ok : ∀ x, oracle x=true ↔ LanguageOfCNF x) : CorrectOracle oracle :=
  fun f => (ok (formulaCode f)).trans (language_iff_sat f)

theorem fast_oracle : CorrectOracle fastLabel := language_oracle fastLabel_correct

private def sample : Formula := [[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]]
#guard (extract fastLabel sample).1.isSome
#guard ((extract fastLabel sample).1.map (fun w => check w sample)) == some true
#guard (extract fastLabel [[⟨0,true⟩],[⟨0,false⟩]]).1.isNone

end PvsNP.CNF.SelfReduction
