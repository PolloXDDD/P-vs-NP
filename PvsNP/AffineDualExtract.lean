import PvsNP.AffineDualParity

/-! Extract independently justified parity implications from arbitrary
ordinary CNF groups, then generate short dual contradictions. Unlike
the exact blocking-clause checker, local implication tests tolerate
redundancy and reordered literals within the scope group. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth.ParityCert
open ParityProjection (value parity)
open Affine (Row System Model Bounded dot row read)

def localCheck (cap m : Nat) (f : Formula) (r : Claim) : Bool :=
  decide (r.1.length≤cap) && Affine.impliesRow m r.1 (Affine.group r.1 f) r.2

def groupClaims (cap m : Nat) (f : Formula) (s : List Nat) : List Claim :=
  ([false,true].map fun b => (s,b)).filter (localCheck cap m f)

def extractClaims (cap m : Nat) (f : Formula) : List Claim :=
  (Affine.scopes f).flatMap (groupClaims cap m f)

theorem group_matrix (cap m : Nat) (f : Formula) (s : List Nat) :
    matrix m (groupClaims cap m f s)=Affine.extractGroup cap m s f := by
  unfold groupClaims matrix Affine.extractGroup
  by_cases le : s.length≤cap
  · cases e : Affine.impliesRow m s (Affine.group s f) false <;>
      cases g : Affine.impliesRow m s (Affine.group s f) true <;>
      simp [le,localCheck,e,g]
  · simp [le,localCheck]

theorem extract_matrix (cap m : Nat) (f : Formula) :
    matrix m (extractClaims cap m f)=Affine.extract cap m f := by
  unfold extractClaims Affine.extract matrix at *
  induction Affine.scopes f with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_append,ih]
    exact congrArg (fun l => l++ss.flatMap (fun s => Affine.extractGroup cap m s f))
      (group_matrix cap m f s)

theorem extracted_checked {cap m : Nat} {f : Formula} {r : Claim}
    (h : r∈extractClaims cap m f) : localCheck cap m f r=true := by
  obtain ⟨s,_,hm⟩ := List.mem_flatMap.mp h
  exact (List.mem_filter.mp hm).2

def verifyDerived (cap m : Nat) (f : Formula) (rs : List Claim) : Bool :=
  rs.all (localCheck cap m f) && evenColumns m rs && parity (rs.map Prod.snd)

theorem dot_ones (w : Bits) : dot (List.replicate w.length true) w=parity w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [dot,parity,List.replicate_succ,ih]

theorem derived_sound {cap m : Nat} {f : Formula} {rs : List Claim}
    (h : verifyDerived cap m f rs=true) : ¬ Satisfiable f := by
  rintro ⟨a,ha⟩
  obtain ⟨both,odd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨checks,even⟩ := Bool.and_eq_true_iff.mp both
  have model : Model (matrix m rs) (Affine.read m a) := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have chk := List.all_eq_true.mp checks s hs
    exact Affine.implies_row_sound (Bool.and_eq_true_iff.mp chk).2 a
      (fun c hc => ha c (List.mem_filter.mp hc).1)
  let mask := List.replicate rs.length true
  have ok : Affine.Dual.verify m (matrix m rs) mask=true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.and_eq_true_iff.mpr
      constructor
      · simp [mask,matrix]
      · apply List.all_eq_true.mpr
        intro i hi
        rw [matrix_column rs (List.mem_range.mp hi)]
        have d := dot_ones (rs.map fun r => r.1.contains i)
        rw [List.length_map] at d
        change (!(dot mask (rs.map fun r => r.1.contains i)))=true
        rw [show dot mask _=parity (rs.map fun r => r.1.contains i) from d]
        exact List.all_eq_true.mp even i hi
    · rw [matrix_charges]
      have d := dot_ones (rs.map Prod.snd)
      rw [List.length_map] at d
      exact d.trans odd
  exact Affine.Dual.verify_sound (matrix_bounded m rs) ok _ model

theorem selected_derived {cap m : Nat} {f : Formula} {rs : List Claim} {mask : Bits}
    (valid : ∀ r∈rs,localCheck cap m f r=true)
    (cert : Affine.Dual.Certificate (matrix m rs) mask) :
    verifyDerived cap m f (Affine.Dual.pick rs mask)=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · exact List.all_eq_true.mpr (fun r hr => valid r (Affine.Dual.pick_subset rs mask hr))
    · apply List.all_eq_true.mpr
      intro i hi
      have h := cert.2.1 i
      rw [matrix_column rs (List.mem_range.mp hi),Affine.Dual.dot_pick] at h
      change (!(parity ((Affine.Dual.pick rs mask).map fun r => r.1.contains i)))=true
      rw [h]
      rfl
  · have h := cert.2.2
    rw [matrix_charges,Affine.Dual.dot_pick] at h
    exact h

def generateDerived (cap m : Nat) (f : Formula) : Option (List Claim) :=
  let rs := extractClaims cap m f
  (Affine.Dual.generate m (matrix m rs)).map (Affine.Dual.pick rs)

theorem generated_derived {cap m : Nat} {f : Formula} {out : List Claim}
    (h : generateDerived cap m f=some out) :
    verifyDerived cap m f out=true ∧ out.length≤2*f.length := by
  unfold generateDerived at h
  cases e : Affine.Dual.generate m (matrix m (extractClaims cap m f)) with
  | none => simp [e] at h
  | some mask =>
    simp [e] at h
    subst out
    refine ⟨selected_derived (fun _ hr => extracted_checked hr)
      (Affine.Dual.generated_certificate (matrix_bounded m _) e),?_⟩
    have len : (extractClaims cap m f).length=(Affine.extract cap m f).length := by
      rw [←extract_matrix cap m f]
      simp [matrix]
    exact Nat.le_trans (Affine.Dual.pick_length _ _) (len ▸ Affine.extract_count cap m f)

theorem generated_iff_extract {cap m : Nat} {f : Formula} :
    (∃ out,generateDerived cap m f=some out) ↔ Affine.solve m (Affine.extract cap m f)=none := by
  change (∃ out,(Affine.Dual.generate m (matrix m (extractClaims cap m f))).map (Affine.Dual.pick (extractClaims cap m f))=some out) ↔ _
  rw [extract_matrix]
  cases e : Affine.Dual.generate m (Affine.extract cap m f) with
  | none =>
    have h := (Affine.Dual.generate_none_iff m _).mp e
    cases y : Affine.solve m (Affine.extract cap m f) <;> simp_all
  | some mask =>
    have h : (Affine.solve m (Affine.extract cap m f)).isSome≠true := by
      intro yes
      have no := (Affine.Dual.generate_none_iff m _).mpr yes
      rw [e] at no
      contradiction
    cases y : Affine.solve m (Affine.extract cap m f) <;> simp_all

theorem generated_sound {cap m : Nat} {f : Formula} {out : List Claim}
    (h : generateDerived cap m f=some out) : ¬ Satisfiable f :=
  derived_sound (generated_derived h).1

theorem fully_affine_complete {cap m : Nat} {f : Formula}
    (h : Affine.fullyAffine cap m f=true) :
    (∃ out,generateDerived cap m f=some out) ↔ ¬ Satisfiable f := by
  rw [generated_iff_extract]
  constructor
  · exact Affine.extract_inconsistent
  · intro no
    cases e : Affine.solve m (Affine.extract cap m f) with
    | none => rfl
    | some a => exact False.elim (no ⟨value a,Affine.affine_witness h e⟩)

end PvsNP.CNF.ResolutionWidth.ParityCert
