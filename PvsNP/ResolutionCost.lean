import PvsNP.ResolutionCapped

/-! Conservative list-traversal charges for the capped checker.
A literal occurrence visit or comparison is one structural unit;
integer bit arithmetic and a Turing-machine implementation are
separate obligations. The cap must be counted in the certificate
(e.g. unary), not supplied as a free exponential resource. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

def scanCharge : Formula → Nat
  | [] => 0
  | c::cs => 1+c.length+scanCharge cs

theorem scan_append (f g : Formula) : scanCharge (f++g)=scanCharge f+scanCharge g := by
  induction f with
  | nil => simp [scanCharge]
  | cons c cs ih => simp [scanCharge,ih,Nat.add_assoc]

theorem scan_bound {cap : Nat} {f : Formula} (fits : FitsWidth cap f) :
    scanCharge f≤(cap+1)*f.length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h := fits c (by simp)
    have t := ih (fun d hd => fits d (by simp [hd]))
    rw [scanCharge,List.length_cons,Nat.mul_succ]
    omega

def parentLength (f : Formula) (i : Nat) : Nat := (f[i]?.map List.length).getD 0

theorem parent_length_bound {cap : Nat} {f : Formula} (fits : FitsWidth cap f) (i : Nat) :
    parentLength f i≤cap := by
  unfold parentLength
  cases e : f[i]? with
  | none => simp
  | some c => exact fits c (List.mem_of_getElem? e)

/-- Charges two reference scans, database append, at most two
sign tests and one strip per parent, and concatenation. If a raw
step succeeds, charge a full width scan of the resulting database.
The latter may reject; the prospective resolvent still has at
most twice the cap. Constants cover the step dispatch. -/
def stepCharge (f : Formula) (s : Step) : Nat :=
  3*f.length+4*(parentLength f s.pos+parentLength f s.neg)+1+
    match step f s with
    | none => 0
    | some g => scanCharge g

theorem step_charge_bound {cap : Nat} {f : Formula} (fits : FitsWidth cap f) (s : Step) :
    stepCharge f s≤(cap+4)*f.length+10*cap+3 := by
  have p := parent_length_bound fits s.pos
  have n := parent_length_bound fits s.neg
  have sc := scan_bound fits
  rw [stepCharge,Nat.add_mul]
  cases e : step f s with
  | none => simp only; omega
  | some g =>
    obtain ⟨p',n',hp,hn,_,rfl⟩ := step_spec e
    have pl := fits p' (List.mem_of_getElem? hp)
    have nl := fits n' (List.mem_of_getElem? hn)
    have r := resolvent_length s.pivot p' n'
    simp only
    rw [scan_append,scanCharge,scanCharge]
    rw [Nat.add_mul] at sc
    omega

def runCharge (cap : Nat) : Formula → List Step → Nat
  | _,[] => 0
  | f,s::ss => stepCharge f s+
      match cappedStep cap f s with
      | none => 0
      | some g => runCharge cap g ss

theorem run_charge_aux {cap : Nat} {f : Formula} (fits : FitsWidth cap f)
    (ss : List Step) (N : Nat) (hN : f.length+ss.length≤N) :
    runCharge cap f ss≤ss.length*((cap+4)*N+10*cap+3) := by
  induction ss generalizing f with
  | nil => simp [runCharge]
  | cons s ss ih =>
    simp only [List.length_cons] at hN
    have hstep := Nat.le_trans (step_charge_bound fits s)
      (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left (cap+4) (show f.length≤N by omega)) _) _)
    rw [runCharge,List.length_cons,Nat.succ_mul]
    cases e : cappedStep cap f s with
    | none => simp only; omega
    | some g =>
      obtain ⟨st,gfit⟩ := capped_step_iff.mp e
      have hlen := step_length st
      have tail := ih gfit (by omega)
      simp only
      omega

theorem run_charge_bound {cap : Nat} {f : Formula} (fits : FitsWidth cap f) (ss : List Step) :
    runCharge cap f ss≤ss.length*((cap+4)*(f.length+ss.length)+10*cap+3) :=
  run_charge_aux fits ss _ (Nat.le_refl _)

/-- Includes the initial width scan and a final complete header
scan for an empty clause, with rejection before the main loop if
the initial cap is violated. -/
def verifyCharge (cap : Nat) (f : Formula) (ss : List Step) : Nat :=
  scanCharge f + if widthOK cap f then
    runCharge cap f ss + match cappedRun cap f ss with
      | none => 0
      | some g => g.length
  else 0

theorem verify_charge_bound (cap : Nat) (f : Formula) (ss : List Step) :
    verifyCharge cap f ss≤scanCharge f+
      ss.length*((cap+4)*(f.length+ss.length)+10*cap+3)+f.length+ss.length := by
  unfold verifyCharge
  cases e : widthOK cap f with
  | false => simp; omega
  | true =>
    have fits := (width_ok_iff _ _).mp e
    have h := run_charge_bound fits ss
    cases v : cappedRun cap f ss with
    | none => simp; omega
    | some g =>
      have len := run_length (capped_run_original v)
      simp
      omega

end PvsNP.CNF.ResolutionProof
