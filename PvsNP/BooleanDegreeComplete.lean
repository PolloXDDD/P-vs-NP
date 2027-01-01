import PvsNP.BooleanDegreeSystem

/-! The full-degree linearization is complete. The existing exact
integer Boolean-quotient telescoping identity is already proved
coefficient-wise; evaluating it with arbitrary formal monomial
values and reducing modulo two preserves the contradiction. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree
open Affine (Model Holds)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem normalized_multiple_linear (y : Bits → Bool) (n : Nat) (c : Clause) (s : Bits) :
    linear y (multiple n c s)=linear y ((clauseFalse n c).map (mulTerm (s,1))) := by
  rw [multiple,linear_normalize]
  simp [mul]

theorem linear_mul_even {n : Nat} {c : Clause} {p : Poly} {y : Bits → Bool}
    (hp : Fits n p) (h : ∀ s : Bits,s.length=n → odd (linear y (multiple n c s))=false) :
    odd (linear y (mul p (clauseFalse n c)))=false := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u hu => hp u (by simp [hu]))
    obtain ⟨s,k⟩ := t
    change odd (linear y ((clauseFalse n c).map (mulTerm (s,k))++mul ts (clauseFalse n c)))=false
    rw [linear_append,odd_add,linear_term_mul,odd_mul,tail,
      ←normalized_multiple_linear y n c s,h s (hp (s,k) (by simp))]
    simp

theorem combine_even {n : Nat} {f : Formula} {hs : Refutation.Certificate} {y : Bits → Bool}
    (fit : ∀ p∈hs,Fits n p)
    (h : ∀ c∈f,∀ s : Bits,s.length=n → odd (linear y (multiple n c s))=false) :
    odd (linear y (Refutation.combine n f hs))=false := by
  induction f generalizing hs with
  | nil => rfl
  | cons c cs ih =>
    cases hs with
    | nil => rfl
    | cons p ps =>
      rw [Refutation.combine,linear_append,odd_add,
        linear_mul_even (fit p (by simp)) (h c (by simp)),
        ih (fun p hp => fit p (by simp [hp])) (fun c hc => h c (by simp [hc]))]
      rfl

theorem full_no_model {n : Nat} {f : Formula}
    (bd : Bounded n f) (no : ¬ Satisfiable f) :
    ¬ ∃ w : Bits,w.length=(basis n n).length ∧ Model (system n n f) w := by
  rintro ⟨w,len,model⟩
  let bs := basis n n
  let y := decode bs w
  have back : bs.map y=w := decode_roundtrip bs w (basis_nodup n n) len
  have m : Model (system n n f) (bs.map y) := by rwa [back]
  have one : odd (linear y (constant n 1))=true := by
    have r := m (coefficients bs (constant n 1),true) (by simp [system,bs])
    unfold Holds at r
    change Affine.dot (coefficients bs (constant n 1)) (bs.map y)=true at r
    rw [coeffs_linear _ _ _ (basis_nodup n n) (by simp [constant,zero_mem])] at r
    exact r
  have zeros (c : Clause) (hc : c∈f) (s : Bits) (sl : s.length=n) :
      odd (linear y (multiple n c s))=false := by
    have r := m (coefficients bs (multiple n c s),false) (by
      apply List.mem_cons.mpr
      exact .inr (List.mem_map.mpr ⟨_,full_product bd hc sl,rfl⟩))
    unfold Holds at r
    change Affine.dot (coefficients bs (multiple n c s)) (bs.map y)=false at r
    rw [coeffs_linear _ _ _ (basis_nodup n n) (fun t ht => full_basis n t.1 (fits_multiple sl t ht))] at r
    exact r
  let hs := Refutation.telescoping n f
  have zero := combine_even (Refutation.telescoping_wf n f).2 zeros
  have accepted := Refutation.complete bd no
  have empty : Refutation.residual n f hs=[] := by
    exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp accepted).2
  have eq : linear y (Refutation.combine n f hs)=linear y (constant n 1) := by
    have z := congrArg (linear y) empty
    rw [Refutation.residual,linear_normalize,linear_sub,linear] at z
    omega
  rw [eq,one] at zero
  contradiction

theorem full_generate {n : Nat} {f : Formula} (bd : Bounded n f) (h : ¬ Satisfiable f) :
    ∃ mask,generate n n f=some mask ∧ verify n n f mask=true := by
  obtain ⟨mask,ok⟩ := (Affine.Dual.generate_iff_unsat (system_bounded n n f)).mpr (full_no_model bd h)
  have g : generate n n f=some mask := by
    simp [generate,(Refutation.bounded_check_iff n f).mpr bd,ok]
  exact ⟨mask,g,generated_verified g⟩

theorem full_iff {n : Nat} {f : Formula} (bd : Bounded n f) :
    (∃ mask,generate n n f=some mask) ↔ ¬ Satisfiable f :=
  ⟨fun ⟨_,h⟩ => generated_sound h,fun h => by
    obtain ⟨mask,g,_⟩ := full_generate bd h
    exact ⟨mask,g⟩⟩

theorem full_verifier_iff {n : Nat} {f : Formula} (bd : Bounded n f) :
    (∃ mask,verify n n f mask=true) ↔ ¬ Satisfiable f :=
  ⟨fun ⟨_,h⟩ => verify_sound h,fun h => by
    obtain ⟨mask,_,ok⟩ := full_generate bd h
    exact ⟨mask,ok⟩⟩

def fullSat (n : Nat) (f : Formula) : Bool :=
  Refutation.boundedCheck n f && (generate n n f).isNone

theorem full_sat {n : Nat} {f : Formula} (bd : Bounded n f) :
    fullSat n f=true ↔ Satisfiable f := by
  cases e : generate n n f with
  | none =>
    simp [fullSat,(Refutation.bounded_check_iff n f).mpr bd,e]
    apply Classical.byContradiction
    intro no
    obtain ⟨mask,g,_⟩ := full_generate bd no
    rw [e] at g
    contradiction
  | some mask =>
    simp [fullSat,e,generated_sound e]

end PvsNP.CNF.BooleanPolynomial.Degree
