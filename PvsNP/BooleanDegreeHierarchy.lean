import PvsNP.BooleanDegreeCost

/-! Increasing the degree preserves every previously available
linear equation and monomial coordinate. Refutation is monotone.
A finite concrete example separates degree two from degree three,
with a formal degree-two model and a verified degree-three mask. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree
open Affine (Model Holds)

theorem basis_subset {n d e : Nat} (le : d≤e) : basis n d⊆basis n e := by
  intro s hs
  obtain ⟨len,wt⟩ := (mem_basis n d s).mp hs
  exact (mem_basis n e s).mpr ⟨len,Nat.le_trans wt le⟩

theorem products_subset {n d e : Nat} (f : Formula) (le : d≤e) :
    products n d (basis n d) f⊆products n e (basis n e) f := by
  intro p hp
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hp
  apply List.mem_flatMap.mpr
  refine ⟨c,hc,?_⟩
  unfold clauseProducts at hm ⊢
  split at hm
  next hd =>
    have he : (InterfaceTable.clauseScope c).length≤e := Nat.le_trans hd le
    simp only [he,ite_true]
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hm
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp h1
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,basis_subset le hs,eq⟩,
      (covered_iff _ _).mpr (fun t ht => basis_subset le ((covered_iff _ _).mp h2 t ht))⟩
  next => contradiction

theorem model_restrict {n d e : Nat} {f : Formula} (le : d≤e) {w : Bits}
    (len : w.length=(basis n e).length) (m : Model (system n e f) w) :
    ∃ u : Bits,u.length=(basis n d).length ∧ Model (system n d f) u := by
  let y := decode (basis n e) w
  have back := decode_roundtrip (basis n e) w (basis_nodup n e) len
  have model : Model (system n e f) ((basis n e).map y) := by rwa [back]
  refine ⟨(basis n d).map y,List.length_map ..,?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hm
  · have z := model (coefficients (basis n e) (constant n 1),true) (by simp [system])
    unfold Holds at z ⊢
    rw [coeffs_linear _ _ _ (basis_nodup n e) (by simp [constant,zero_mem])] at z
    rw [coeffs_linear _ _ _ (basis_nodup n d) (by simp [constant,zero_mem])]
    exact z
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have ep := products_subset f le hp
    have z := model (coefficients (basis n e) p,false) (by
      apply List.mem_cons.mpr
      exact .inr (List.mem_map.mpr ⟨p,ep,rfl⟩))
    unfold Holds at z ⊢
    rw [coeffs_linear _ _ _ (basis_nodup n e) (product_spec ep).1] at z
    rw [coeffs_linear _ _ _ (basis_nodup n d) (product_spec hp).1]
    exact z

theorem monotone_refutation {n d e : Nat} {f : Formula} {mask : Bits}
    (le : d≤e) (h : generate n d f=some mask) :
    ∃ out,generate n e f=some out := by
  obtain ⟨bd,cert⟩ := Bool.and_eq_true_iff.mp (generated_verified h)
  have no : ¬∃ w : Bits,w.length=(basis n e).length ∧ Model (system n e f) w := by
    rintro ⟨w,len,m⟩
    obtain ⟨u,_,mu⟩ := model_restrict le len m
    exact Affine.Dual.verify_sound (system_bounded n d f) cert u mu
  obtain ⟨out,ok⟩ := (Affine.Dual.generate_iff_unsat (system_bounded n e f)).mpr no
  exact ⟨out,by simp [generate,bd,ok]⟩

/-- The non-affine UNKNOWN example from the earlier scope-based
checker: two implication chains force contradictory values of x0. -/
def chainConflict : Formula :=
  [[⟨0,false⟩,⟨1,true⟩],[⟨1,false⟩,⟨2,true⟩],[⟨2,false⟩,⟨0,false⟩],
   [⟨0,true⟩,⟨3,true⟩],[⟨3,false⟩,⟨4,true⟩],[⟨4,false⟩,⟨0,true⟩]]

def degreeTwoModel : Bits :=
  [true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false]

def degreeThreeMask : Bits :=
  (List.range 115).map ([0,1,4,33,39,55,56,77,90,96] : List Nat).contains

def checkModel (rs : Affine.System) (a : Bits) : Bool :=
  rs.all fun r => Affine.dot r.1 a==r.2

theorem check_model_iff (rs : Affine.System) (a : Bits) :
    checkModel rs a=true ↔ Model rs a := by
  simp [checkModel,Model,Holds,List.all_eq_true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_two_model :
    degreeTwoModel.length=(basis 5 2).length ∧
      Model (system 5 2 chainConflict) degreeTwoModel := by
  refine ⟨by decide,(check_model_iff _ _).mp ?_⟩
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_three_verified : verify 5 3 chainConflict degreeThreeMask=true := by decide

theorem degree_two_fails : generate 5 2 chainConflict=none := by
  cases e : generate 5 2 chainConflict with
  | none => rfl
  | some mask =>
    have cert := (Bool.and_eq_true_iff.mp (generated_verified e)).2
    exact False.elim (Affine.Dual.verify_sound (system_bounded 5 2 chainConflict)
      cert _ degree_two_model.2)

theorem chain_unsat : ¬ Satisfiable chainConflict := verify_sound degree_three_verified

theorem degree_three_succeeds : ∃ mask,generate 5 3 chainConflict=some mask := by
  have no : ¬∃ w : Bits,w.length=(basis 5 3).length ∧ Model (system 5 3 chainConflict) w := by
    rintro ⟨w,_,model⟩
    exact Affine.Dual.verify_sound (system_bounded 5 3 chainConflict)
      (Bool.and_eq_true_iff.mp degree_three_verified).2 w model
  obtain ⟨mask,ok⟩ := (Affine.Dual.generate_iff_unsat (system_bounded 5 3 chainConflict)).mpr no
  exact ⟨mask,by simp [generate,(Bool.and_eq_true_iff.mp degree_three_verified).1,ok]⟩

end PvsNP.CNF.BooleanPolynomial.Degree
