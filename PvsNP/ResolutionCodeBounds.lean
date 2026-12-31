import PvsNP.ResolutionCode
import PvsNP.ResolutionWide

/-! The structural verifier charge is polynomial in the explicit
unary proof word length; this includes the cap and all references.
This is a representation-level operation bound, not a verified
transition count in the original Turing machine yet. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (wideClause)
open BooleanPolynomial.Refutation (wideConflict negativeUnits)

def wordCharge (f : Formula) (w : Bits) : Nat :=
  2*w.length+1+match decodeProof w with
  | none => 0
  | some (cap,ss) => verifyCharge cap f ss

theorem word_charge_bound (f : Formula) (w : Bits) :
    wordCharge f w≤2*w.length+1+scanCharge f+
      w.length*((w.length+4)*(f.length+w.length)+10*w.length+3)+f.length+w.length := by
  unfold wordCharge
  cases e : decodeProof w with
  | none => simp only; omega
  | some r =>
    obtain ⟨cap,ss⟩ := r
    have b := decoded_bounds e
    have hc : cap≤w.length := by omega
    have hs : ss.length≤w.length := by omega
    have hm := Nat.mul_le_mul (Nat.add_le_add_right hc 4) (Nat.add_le_add_left hs f.length)
    have ht := Nat.add_le_add_right (Nat.add_le_add hm (Nat.mul_le_mul_left 10 hc)) 3
    have hp := Nat.mul_le_mul hs ht
    have q := verify_charge_bound cap f ss
    simp only
    omega

theorem encode_nats_length (ns : List Nat) : (encodeNats ns).length=natWeight ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (unary n++encodeNats ns).length=_
    simp [unary,natWeight,ih]
    omega

theorem weight_append (ns ms : List Nat) : natWeight (ns++ms)=natWeight ns+natWeight ms := by
  induction ns with
  | nil => simp [natWeight]
  | cons n ns ih => simp [natWeight,ih,Nat.add_assoc]

theorem chain_weight (next parent k N : Nat)
    (hp : parent≤N) (hn : next+k≤N) :
    natWeight ((chain next parent k).flatMap stepNats)≤k*(3*N+3) := by
  induction k generalizing next parent with
  | zero => simp [chain,natWeight]
  | succ k ih =>
    have h := ih (next+1) next (by omega) (by omega)
    change natWeight (stepNats ⟨k,parent,k+1⟩ ++ (chain (next+1) next k).flatMap stepNats)≤_
    rw [weight_append,Nat.succ_mul]
    change k+1+(parent+1+(k+1+1+0))+natWeight ((chain (next+1) next k).flatMap stepNats)≤_
    -- The current Nat fields are all at most N.
    omega

theorem wide_proof_code_bound (n : Nat) :
    (encodeProof n (wideProof n)).length≤n+1+n*(3*(2*n+1)+3) := by
  unfold encodeProof
  rw [encode_nats_length,natWeight]
  have h := chain_weight (n+1) 0 n (2*n+1) (by omega) (by omega)
  exact Nat.add_le_add_left h _

theorem suffix_width (n cap : Nat) (h : n≤cap) : FitsWidth cap (suffixClauses n) := by
  induction n with
  | zero => simp [suffixClauses,FitsWidth]
  | succ n ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hm
    · simp [wideClause]; omega
    · exact ih (by omega) c hm

theorem wide_fits (n : Nat) : FitsWidth n (wideConflict n) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hm
  · simp [wideClause]
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have lt := List.mem_range.mp hi
    simp
    omega

theorem wide_capped (n : Nat) : verifyCapped n (wideConflict n) (wideProof n)=true := by
  have ok := wide_verified n
  obtain ⟨g,runok,em⟩ := (verify_iff _ _).mp ok
  have eq : run (wideConflict n) (wideProof n)=some (wideConflict n++suffixClauses n) := by
    rw [←compile_projects,wide_compiles]
    rfl
  rw [eq] at runok
  have eg := Option.some.inj runok
  subst g
  have fits : FitsWidth n (wideConflict n++suffixClauses n) := by
    intro c hc
    exact (List.mem_append.mp hc).elim (wide_fits n c) (suffix_width n n (Nat.le_refl _) c)
  simp [verifyCapped,(width_ok_iff _ _).mpr (wide_fits n),
    capped_run_of_original eq fits,List.any_eq_true,List.isEmpty_iff]
  exact List.mem_append.mp em

theorem wide_word (n : Nat) : verifyWord (wideConflict n) (encodeProof n (wideProof n))=true := by
  simp [verifyWord,proof_roundtrip,wide_capped]

theorem wide_word_gap (n : Nat) :
    ∃ w,verifyWord (wideConflict n) w=true ∧ w.length≤n+1+n*(3*(2*n+1)+3) ∧
      ∀ hs,BooleanPolynomial.Refutation.check n (wideConflict n) hs=true →
        2^n≤BooleanPolynomial.Refutation.terms hs :=
  ⟨encodeProof n (wideProof n),wide_word n,wide_proof_code_bound n,
    fun _ => BooleanPolynomial.Refutation.exact_lower⟩

end PvsNP.CNF.ResolutionProof
