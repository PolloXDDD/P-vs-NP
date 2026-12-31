import PvsNP.RankBounds

/-! An identity minor forces at least as many separated terms over
every nontrivial residue ring, including composite moduli. The proof
counts all p-ary linear combinations of its rows; no division or
integral-domain premise is used. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube.ResidueRank
open BooleanPolynomial (Congruent congr_add congr_mul)
open DecisionDiagram.Branching.CoverTable.Signed (sum_const)

structure Term where
  left : Nat → Int
  right : Nat → Int

def matrix (ts : List Term) (i j : Nat) : Int :=
  match ts with
  | [] => 0
  | t::tail => t.left i*t.right j+matrix tail i j

def mix : List Nat → (Nat → Int) → Int
  | [],_ => 0
  | c::cs,f => (c:Int)*f 0+mix cs (fun i => f (i+1))

theorem mix_add (w : List Nat) (f g : Nat → Int) :
    mix w (fun i => f i+g i)=mix w f+mix w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons c cs ih => simp only [mix,ih,Int.mul_add]; omega

theorem mix_mul (w : List Nat) (f : Nat → Int) (k : Int) :
    mix w (fun i => f i*k)=mix w f*k := by
  induction w generalizing f with
  | nil => simp [mix]
  | cons c cs ih => simp only [mix,ih,Int.add_mul,Int.mul_assoc]

theorem mix_congr {p : Int} (w : List Nat) {f g : Nat → Int}
    (h : ∀ i,i<w.length → Congruent p (f i) (g i)) :
    Congruent p (mix w f) (mix w g) := by
  induction w generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    exact congr_add (congr_mul (show Congruent p (c:Int) c from rfl) (h 0 (by simp)))
      (ih (fun i hi => h (i+1) (by simp; omega)))

theorem mix_zero (w : List Nat) : mix w (fun _ => 0)=0 := by
  induction w with
  | nil => rfl
  | cons c cs ih => simp [mix,ih]

theorem mix_delta (w : List Nat) (j : Nat) :
    mix w (fun i => if i=j then 1 else 0)=(w[j]?.getD 0 : Nat) := by
  induction w generalizing j with
  | nil => rfl
  | cons c cs ih =>
    cases j with
    | zero =>
      change (c:Int)*1+mix cs (fun i => if i+1=0 then 1 else 0)=c
      have e : (fun i : Nat => if i+1=0 then (1:Int) else 0)=(fun _ => 0) := by
        funext i
        simp
      rw [e,mix_zero]
      simp
    | succ j =>
      simp only [mix,show 0≠j+1 from by omega,ite_false,Int.mul_zero,Int.zero_add,
        Nat.add_right_cancel_iff,List.getElem?_cons_succ]
      exact ih j

def combine (w : List Nat) (ts : List Term) (j : Nat) : Int :=
  match ts with
  | [] => 0
  | t::tail => mix w t.left*t.right j+combine w tail j

theorem mix_matrix (w : List Nat) (ts : List Term) (j : Nat) :
    mix w (fun i => matrix ts i j)=combine w ts j := by
  induction ts with
  | nil => exact mix_zero w
  | cons t ts ih =>
    simp only [matrix,mix_add,mix_mul,combine,ih]

def code (p : Nat) (w : List Nat) (ts : List Term) : List Nat :=
  ts.map fun t => (mix w t.left%(p:Int)).toNat

theorem code_combine {p : Nat} (hp : 0<p) {u v : List Nat} {ts : List Term}
    (h : code p u ts=code p v ts) (j : Nat) :
    Congruent (p:Int) (combine u ts j) (combine v ts j) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have e : (mix u t.left%(p:Int)).toNat=(mix v t.left%(p:Int)).toNat ∧
        code p u ts=code p v ts := by simpa [code] using h
    have up := Int.emod_nonneg (mix u t.left) (by omega : (p:Int)≠0)
    have vp := Int.emod_nonneg (mix v t.left) (by omega : (p:Int)≠0)
    have eq := congrArg (fun n : Nat => (n:Int)) e.1
    rw [Int.toNat_of_nonneg up,Int.toNat_of_nonneg vp] at eq
    exact congr_add (congr_mul eq (show Congruent (p:Int) (t.right j) (t.right j) from rfl))
      (ih e.2)

def words (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (List.range p).flatMap fun c => (words p d).map (c::·)

theorem words_length (p d : Nat) : (words p d).length=p^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [words,List.length_flatMap,sum_const,ih,Nat.pow_succ,Nat.mul_comm]

theorem words_spec {p d : Nat} {w : List Nat} :
    w∈words p d ↔ w.length=d ∧ ∀ i∈w,i<p := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    constructor
    · intro h
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact ⟨by simp [(ih.mp hv).1],fun i hi => by
        rcases List.mem_cons.mp hi with rfl | hi
        · exact List.mem_range.mp hc
        · exact (ih.mp hv).2 i hi⟩
    · rintro ⟨len,all⟩
      cases w with
      | nil => simp at len
      | cons c cs =>
        exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (all c (by simp)),
          List.mem_map.mpr ⟨cs,ih.mpr ⟨by simpa using len,fun i hi => all i (by simp [hi])⟩,rfl⟩⟩

theorem words_nodup (p d : Nat) : (words p d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun i _ => ?_,?_⟩
    · exact ParityProjection.nodup_map_inj ih (i::·) (by simp)
    · apply List.nodup_range.imp
      intro i j ne u hu v hv eq
      obtain ⟨us,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨vs,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj eq).1

theorem code_mem {p : Nat} (hp : 0<p) (w : List Nat) (ts : List Term) :
    code p w ts∈words p ts.length := by
  apply words_spec.mpr
  refine ⟨by simp [code],?_⟩
  intro i hi
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
  have nn := Int.emod_nonneg (mix w t.left) (by omega : (p:Int)≠0)
  exact (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ (by omega))

def IdentityMinor (p d : Nat) (ts : List Term) : Prop :=
  ∀ i<d,∀ j<d,Congruent (p:Int) (matrix ts i j) (if i=j then 1 else 0)

theorem mix_identity {p d : Nat} {ts : List Term} (h : IdentityMinor p d ts)
    {w : List Nat} (len : w.length=d) {j : Nat} (hj : j<d) :
    Congruent (p:Int) (combine w ts j) (w[j]?.getD 0 : Nat) := by
  rw [←mix_matrix,←mix_delta w j]
  exact mix_congr w (fun i hi => h i (by omega) j hj)

theorem code_injective {p d : Nat} (hp : 1<p) {ts : List Term} (h : IdentityMinor p d ts)
    {u v : List Nat} (hu : u∈words p d) (hv : v∈words p d)
    (eq : code p u ts=code p v ts) : u=v := by
  obtain ⟨lu,bu⟩ := words_spec.mp hu
  obtain ⟨lv,bv⟩ := words_spec.mp hv
  apply List.ext_getElem (lu.trans lv.symm)
  intro j ju jv
  have hj : j<d := by omega
  have a := mix_identity h lu hj
  have b := mix_identity h lv hj
  have c := code_combine (by omega : 0<p) eq j
  have e := a.symm.trans (c.trans b)
  unfold Congruent at e
  rw [List.getElem?_eq_getElem ju,List.getElem?_eq_getElem jv] at e
  simp only [Option.getD_some] at e
  have h1 := bu u[j] (List.mem_of_getElem rfl)
  have h2 := bv v[j] (List.mem_of_getElem rfl)
  rw [Int.emod_eq_of_lt (by omega) (by omega : (u[j]:Int)<p),
    Int.emod_eq_of_lt (by omega) (by omega : (v[j]:Int)<p)] at e
  exact Int.natCast_inj.mp e

/-- A unit diagonal identity minor of dimension d needs d separated
terms, for every integer modulus p>1. -/
theorem identity_rank_lower {p d : Nat} (hp : 1<p) {ts : List Term}
    (h : IdentityMinor p d ts) : d≤ts.length := by
  let codes := (words p d).map (fun w => code p w ts)
  have nd : codes.Nodup := by
    unfold codes
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (words_nodup p d).imp_of_mem (fun hu hv ne eq => ne (code_injective hp h hu hv eq))
  have sub : codes ⊆ words p ts.length := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact code_mem (by omega) u ts
  have bound := nd.length_le_of_subset sub
  simp [codes,words_length] at bound
  apply Classical.byContradiction
  intro no
  have lt := Nat.pow_lt_pow_right hp (by omega : ts.length<d)
  omega

end PvsNP.CNF.RankCube.ResidueRank
