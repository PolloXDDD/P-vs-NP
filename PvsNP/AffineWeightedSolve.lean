import PvsNP.AffineWeightedCost

/-! Reuse one weighted table for the verdict, exact count, and
constructive certificate; the caller need not rebuild it. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open Frontier (State scalar)

structure Certificate where
  positive : Nat
  negative : Nat
  exactLevel : Bool
  charges : State

def certificate (n k : Nat) (es : Events) : Certificate :=
  let t := table n (k+1) es
  let rows := t.take k
  let (pos,neg) := collect 0 (0,0) rows
  ⟨pos,neg,scalar (t[k]?.getD [])==0,integrate 0 [] rows⟩

theorem certificate_summary (n k : Nat) (es : Events) :
    (((certificate n k es).positive,(certificate n k es).negative),(certificate n k es).exactLevel)=summary n k es := by
  unfold certificate summary
  cases collect 0 (0,0) ((table n (k+1) es).take k) <;> rfl

theorem certificate_charges (n k : Nat) (es : Events) :
    (certificate n k es).charges=signedState n k es := by
  unfold certificate signedState
  simp only [table_exact,wlist_take]

def solve (n k : Nat) (p : Problem) : Option Bool × Option Nat × Option Bits :=
  let c := certificate n k p.2
  let base := 2^p.1.key.free
  let verdict := massVerdict k base c.positive c.negative c.exactLevel
  let exactCount := if c.exactLevel then some (base+c.negative-c.positive) else none
  let a := if k%2==1 || c.exactLevel then
    chargedWitness n p.1.key.free ⟨p,c.charges⟩ else none
  (verdict,exactCount,a)

theorem solve_exact (n k : Nat) (p : Problem) :
    solve n k p=(test n k p,count n k p,witness n k p) := by
  have h := certificate_summary n k p.2
  have pos := congrArg (fun s : (Nat × Nat) × Bool => s.1.1) h
  have neg := congrArg (fun s : (Nat × Nat) × Bool => s.1.2) h
  have ex := congrArg Prod.snd h
  dsimp only at pos neg ex
  unfold solve test count witness
  dsimp only
  rw [pos,neg,ex,certificate_charges]
  rfl

theorem solve_full {n : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p) :
    let c := countForms n p.1.basis (clauses p.2)
    (solve n p.2.length p).1=some (Decidable.decide (c>0)) ∧
      (solve n p.2.length p).2.1=some c ∧
      (c>0 → ∃ a,(solve n p.2.length p).2.2=some a ∧ a.length=n ∧ allowed p a=true) := by
  dsimp only
  rw [solve_exact,test_exact hp,full_count hp hc]
  have empty := all_levels_exact hp.2
  cases e : higherTest n p.2.length p with
  | none =>
    have h := higher_test_complete (p:=p) empty
    simp [e] at h
  | some b =>
    have h := higher_test_sound hp hc e
    have eq : b=Decidable.decide (countForms n p.1.basis (clauses p.2)>0) :=
      Bool.eq_iff_iff.mpr (h.trans (Iff.of_eq decide_eq_true_eq.symm))
    refine ⟨by simp [eq],rfl,?_⟩
    intro sat
    obtain ⟨a,ha⟩ := witness_full hp hc sat
    exact ⟨a,ha,witness_sound hp ha⟩

end PvsNP.CNF.Affine.Union.Weighted
