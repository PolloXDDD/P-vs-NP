import PvsNP.BooleanCalculusBounds
import PvsNP.AffineFourierBoundary
import PvsNP.AffineFourierQuotientPlan

/-! Finite F2 column maps and homogeneous Gaussian kernel generators.
No enumeration of all coefficient words is used in the generator. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Affine (dot addBits Model Bounded Plan buildPlan evalForm)
open Affine.Fourier (unitSeeds unit_seeds_length unit_seed_width dot_symm dot_right_zero)
open ParityProjection (value)

def Width (n : Nat) (rs : List Bits) : Prop := ∀ r∈rs,r.length=n

def sum (n : Nat) : Bits → List Bits → Bits
  | b::bs,r::rs => if b then addBits r (sum n bs rs) else sum n bs rs
  | _,_ => List.replicate n false

theorem sum_length {n : Nat} {rs : List Bits} (h : Width n rs) (w : Bits) :
    (sum n w rs).length=n := by
  induction w generalizing rs with
  | nil => simp [sum]
  | cons b bs ih =>
    cases rs with
    | nil => simp [sum]
    | cons r rs =>
      have tail := ih (rs := rs) (fun r hr => h r (by simp [hr]))
      cases b <;> simp [sum,tail,Affine.add_bits_length,h r (by simp)]

theorem sum_dot (n : Nat) (w : Bits) (rs : List Bits) (a : Bits) :
    dot (sum n w rs) a=dot w (rs.map fun r => dot r a) := by
  induction w generalizing rs with
  | nil => simp [sum,Affine.zero_replicate_dot,Affine.dot]
  | cons b bs ih =>
    cases rs with
    | nil => simp [sum,Affine.zero_replicate_dot,Affine.dot]
    | cons r rs =>
      cases b <;> simp [sum,Affine.dot,Affine.dot_add,ih]

theorem value_xor (a b : Bits) (i : Nat) :
    value (addBits a b) i=Bool.xor (value a i) (value b i) := by
  induction a generalizing b i with
  | nil =>
    cases i <;> simp [addBits,value]
  | cons x xs ih =>
    cases b with
    | nil => cases i <;> simp [addBits,value]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem value_zero (n i : Nat) : value (List.replicate n false) i=false := by
  induction n generalizing i with
  | zero => simp [value]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.replicate_succ]; exact ih i

theorem sum_value (n : Nat) (w : Bits) (rs : List Bits) (i : Nat) :
    value (sum n w rs) i=dot w (rs.map fun r => value r i) := by
  induction w generalizing rs with
  | nil => simp [sum,value_zero,Affine.dot]
  | cons b bs ih =>
    cases rs with
    | nil => simp [sum,value_zero,Affine.dot]
    | cons r rs => cases b <;> simp [sum,value_xor,ih,Affine.dot]

theorem value_ext {a b : Bits} (h : a.length=b.length)
    (e : ∀ i,value a i=value b i) : a=b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have xy : x=y := e 0
      have tail : ∀ i,value xs i=value ys i := fun i => e (i+1)
      simp [xy,ih (by simpa using h) tail]

theorem dot_unit_columns {n : Nat} (s w : Bits) (len : w.length=n) :
    dot w ((unitSeeds n).map fun u => dot s u)=dot s w := by
  induction n generalizing s w with
  | zero =>
    have z : w=[] := List.length_eq_zero_iff.mp len
    subst w
    cases s <;> rfl
  | succ n ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      have bl : bs.length=n := by simpa using len
      cases s with
      | nil =>
        have eq : (unitSeeds n).map (fun _ => false)=List.replicate n false := by
          simpa only [unit_seeds_length] using (List.map_eq_replicate_iff.mpr (fun _ _ => rfl) : (unitSeeds n).map (fun _ => false)=List.replicate (unitSeeds n).length false)
        simp [Affine.dot,unitSeeds,eq,dot_right_zero]
      | cons c cs =>
        simp [unitSeeds,List.map_map,Function.comp_def,Affine.dot,dot_right_zero,ih cs bs bl,Bool.and_comm]

def Kernel (rs : Affine.System) : Prop := ∀ r∈rs,r.2=false

theorem zero_model {rs : Affine.System} (h : Kernel rs) (n : Nat) :
    Model rs (List.replicate n false) := by
  intro r hr
  simp [Affine.Holds,dot_right_zero,h r hr]

def kernelGenerators (n : Nat) (rs : Affine.System) : List Bits :=
  match buildPlan n rs with
  | none => []
  | some p => (unitSeeds p.freeCount).map p.run

theorem kernel_plan_exists {n : Nat} {rs : Affine.System} (bd : Affine.Bounded n rs)
    (h : Kernel rs) : ∃ p,buildPlan n rs=some p := by
  cases e : buildPlan n rs with
  | none => exact False.elim (Affine.plan_inconsistent bd (by simp) (zero_model h n) e)
  | some p => exact ⟨p,rfl⟩

theorem plan_forms_offset {n : Nat} {rs : Affine.System} {p : Plan}
    (bd : Affine.Bounded n rs) (h : Kernel rs) (e : buildPlan n rs=some p) :
    ∀ r∈p.forms,r.2=false := by
  have width := (Affine.plan_sound bd e).1
  obtain ⟨w,wl,run⟩ := Affine.plan_covers bd (by simp) (zero_model h n) e
  have seed := Affine.Fourier.free_seed_run p wl
  rw [run] at seed
  have aux (q : Plan) : Affine.Fourier.freeSeed q (List.replicate q.width false)=List.replicate q.freeCount false := by
    induction q with
    | done => rfl
    | free t ih => simp [Affine.Fourier.freeSeed,Plan.width,Plan.freeCount,List.replicate_succ,ih]
    | pivot r t ih => simp [Affine.Fourier.freeSeed,Plan.width,Plan.freeCount,List.replicate_succ,ih]
  have zeros : Affine.Fourier.freeSeed p (List.replicate n false)=List.replicate p.freeCount false := by
    rw [←width]
    exact aux p
  rw [zeros] at seed
  subst w
  have forms := p.forms_eval _ (by simp : (List.replicate p.freeCount false).length=p.freeCount)
  rw [run] at forms
  intro r hr
  obtain ⟨i,il,eq⟩ := List.mem_iff_getElem.mp hr
  have atI := congrArg (fun a : Bits => value a i) forms
  have eleft : value (List.map (fun r => evalForm r (List.replicate p.freeCount false)) p.forms) i=
      evalForm r (List.replicate p.freeCount false) := by
    unfold value
    rw [List.getElem?_map,List.getElem?_eq_getElem il,eq]
    rfl
  rw [eleft,value_zero,evalForm,dot_right_zero] at atI
  simpa using atI

theorem plan_span {n : Nat} {rs : Affine.System} {p : Plan}
    (bd : Affine.Bounded n rs) (h : Kernel rs) (e : buildPlan n rs=some p)
    (w : Bits) (wl : w.length=p.freeCount) :
    sum n w ((unitSeeds p.freeCount).map p.run)=p.run w := by
  have ps := Affine.plan_sound bd e
  have fw := plan_forms_offset bd h e
  have width : Width n ((unitSeeds p.freeCount).map p.run) := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    rw [p.run_length,ps.1]
  apply value_ext ((sum_length width w).trans (ps.1.symm.trans (p.run_length w).symm))
  intro i
  rw [sum_value,List.map_map]
  by_cases il : i<p.forms.length
  · let r := p.forms[i]
    have hr : r∈p.forms := List.getElem_mem il
    have eval_at (v : Bits) (vl : v.length=p.freeCount) :
        value (p.run v) i=dot r.1 v := by
      rw [←p.forms_eval v vl]
      unfold value
      rw [List.getElem?_map,List.getElem?_eq_getElem il]
      simp [r,evalForm,fw r hr]
    have mapEq : (unitSeeds p.freeCount).map (fun u => value (p.run u) i)=
        (unitSeeds p.freeCount).map (dot r.1) := by
      apply List.map_congr_left
      intro u hu
      exact eval_at u (unit_seed_width hu)
    rw [show (fun u => value (p.run u) i) = (value · i) ∘ p.run from rfl] at mapEq
    rw [mapEq,dot_unit_columns r.1 w wl,eval_at w wl]
  · have off (v : Bits) : value (p.run v) i=false := by
      have nle : (p.run v).length≤i := by rw [p.run_length,←p.forms_length]; omega
      unfold value
      rw [List.getElem?_eq_none nle]
      rfl
    rw [off]
    have eq : (unitSeeds p.freeCount).map ((value · i) ∘ p.run)=
        List.replicate p.freeCount false := by
      simpa only [unit_seeds_length] using (List.map_eq_replicate_iff.mpr (fun u _ => off u) : (unitSeeds p.freeCount).map ((value · i) ∘ p.run)=List.replicate (unitSeeds p.freeCount).length false)
    rw [eq,dot_right_zero]

theorem kernel_generators_spec {n : Nat} {rs : Affine.System}
    (bd : Affine.Bounded n rs) (h : Kernel rs) :
    Width n (kernelGenerators n rs) ∧
      (kernelGenerators n rs).length≤n ∧
      (∀ w∈kernelGenerators n rs, Model rs w) ∧
      (∀ a : Bits,a.length=n → Model rs a →
        ∃ mask : Bits, mask.length=(kernelGenerators n rs).length ∧
          sum n mask (kernelGenerators n rs)=a) := by
  obtain ⟨p,e⟩ := kernel_plan_exists bd h
  have ps := Affine.plan_sound bd e
  unfold kernelGenerators
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    rw [p.run_length,ps.1]
  · simp [unit_seeds_length]
    have h := Affine.Fourier.pivot_free_width p
    omega
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact ps.2 u
  · intro a al m
    obtain ⟨w,wl,run⟩ := Affine.plan_covers bd al m e
    exact ⟨w,by simp [unit_seeds_length,wl],(plan_span bd h e w wl).trans run⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
