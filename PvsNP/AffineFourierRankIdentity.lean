import PvsNP.AffineFourierNullity

/-! The dimension of a common annihilator is computable from
three primal Gaussian nullities, without constructing dual rows. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator total total_add total_mul total_congr indicator_and)

theorem total_exchange (m n : Nat) (f : Bits → Bits → Int) :
    total m (fun a => total n (f a))=total n (fun b => total m (fun a => f a b)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [total,ih,←total_add]

theorem total_delta (n : Nat) (a : Bits) (ha : a.length=n) (c : Int) :
    total n (fun b => if a=b then c else 0)=c := by
  induction n generalizing a with
  | zero => have e : a=[] := List.length_eq_zero_iff.mp ha; simp [e,total]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      have l : xs.length=n := by simpa using ha
      cases x <;> simp [total,ih xs l,total_const]

theorem total_delta_weight (n : Nat) (a : Bits) (ha : a.length=n) (f : Bits → Int) :
    total n (fun b => if a=b then f b else 0)=f a := by
  rw [←total_delta n a ha (f a)]
  apply total_congr
  intro b _
  split <;> simp_all

theorem chi_symm (a b : Bits) : chi a b=chi b a := by
  simp [chi,dot_symm]

def spectrum (n : Nat) (s : Space) (mask : Bits) : Int :=
  total n (fun a => indicator (systemTest s.basis a)*chi mask a)

theorem spectrum_pair {n : Nat} (p q : Space) :
    total n (fun s => spectrum n p s*spectrum n q s)=
      (2:Int)^n*total n (fun a => indicator (systemTest p.basis a && systemTest q.basis a)) := by
  have e : total n (fun s => spectrum n p s*spectrum n q s)=
      total n (fun s => total n (fun a => total n (fun b =>
        (indicator (systemTest p.basis a)*indicator (systemTest q.basis b))*(chi s a*chi s b)))) := by
    apply total_congr
    intro s _
    rw [spectrum,spectrum]
    rw [Int.mul_comm,←total_mul]
    apply total_congr
    intro a _
    rw [Int.mul_comm (total n (fun a => indicator (systemTest q.basis a)*chi s a)) _,←total_mul]
    apply total_congr
    intro b _
    ac_rfl
  rw [e,total_exchange n n]
  calc
    _ = total n (fun a => total n (fun b => total n (fun s =>
        (indicator (systemTest p.basis a)*indicator (systemTest q.basis b))*(chi s a*chi s b)))) := by
      apply total_congr
      intro a _
      exact total_exchange n n _
    _ = total n (fun a => total n (fun b => if a=b then
        (2:Int)^n*(indicator (systemTest p.basis a)*indicator (systemTest q.basis b)) else 0)) := by
      apply total_congr
      intro a ha
      apply total_congr
      intro b hb
      rw [total_mul]
      have z : (fun s => chi s a*chi s b)=(fun s => chi a s*chi b s) := by
        funext s
        rw [chi_symm s a,chi_symm s b]
      rw [z,inner_product ha hb]
      split <;> simp [Int.mul_comm]
    _ = _ := by
      rw [←total_mul]
      apply total_congr
      intro a ha
      rw [total_delta_weight n a ha]
      rw [indicator_and]

theorem total_space {n : Nat} {s : Space} (hs : s.Valid n) :
    total n (fun a => indicator (systemTest s.basis a))=(2:Int)^s.key.free := by
  rw [total_filter_length]
  change Int.ofNat (models n s).length=_
  rw [models_length hs]
  norm_cast

/-- Orthogonal intersection identity. All four spaces are nonempty;
the first two must be homogeneous (contain zero). -/
theorem boundary_dimension_identity {n : Nat} {p q b t : Space}
    (hp : p.Valid n) (hq : q.Valid n) (hb : b.Valid n) (ht : t.Valid n)
    (zp : Model p.basis (List.replicate n false))
    (zq : Model q.basis (List.replicate n false))
    (eb : Equiv n b.basis (boundaryRows p q))
    (et : Equiv n t.basis (p.basis++q.basis)) :
    b.key.free+p.key.free+q.key.free=n+t.key.free := by
  have left : total n (fun s => spectrum n p s*spectrum n q s)=
      (2:Int)^(p.key.free+q.key.free)*total n (fun s => indicator (systemTest b.basis s)) := by
    rw [←total_mul]
    apply total_congr
    intro s len
    rw [spectrum,spectrum,kernel_character hp zp,kernel_character hq zq]
    have e : systemTest b.basis s=(impliedRow p (s,false) && impliedRow q (s,false)) := by
      apply Bool.eq_iff_iff.mpr
      rw [system_test_exact,eb s len,boundary_rows_exact hp hq,Bool.and_eq_true]
    rw [e,Int.pow_add]
    cases impliedRow p (s,false) <;> cases impliedRow q (s,false) <;> simp [indicator]
  have right : total n (fun a => indicator (systemTest p.basis a && systemTest q.basis a))=
      total n (fun a => indicator (systemTest t.basis a)) := by
    apply total_congr
    intro a len
    congr 1
    rw [←system_append]
    apply Bool.eq_iff_iff.mpr
    rw [system_test_exact,system_test_exact,et a len]
  have e := spectrum_pair (n:=n) p q
  rw [left,right,total_space hb,total_space ht,←Int.pow_add,←Int.pow_add] at e
  have eq : (2:Nat)^(p.key.free+q.key.free+b.key.free)=2^(n+t.key.free) := by exact_mod_cast e
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq)
  have ge := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq eq.symm)
  omega

theorem prefix_zero (n : Nat) (rs : System) (f : FormCNF) :
    Model (prefixRows rs f) (List.replicate n false) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact dot_right_zero _ _
  · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    exact dot_right_zero _ _

theorem prefix_append (rs : System) (l r : FormCNF) :
    prefixRows rs (l++r)=prefixRows rs l++homogeneous r := by
  simp [prefixRows,homogeneous,List.flatMap_append,List.append_assoc]

theorem model_append {rs ss : System} {a : Bits} :
    Model (rs++ss) a ↔ Model rs a ∧ Model ss a := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left _ hr),fun r hr => h r (List.mem_append_right _ hr)⟩
  · rintro ⟨m,k⟩ r hr
    exact (List.mem_append.mp hr).elim (m r) (k r)

def nullity (_n : Nat) (s : Option Space) : Nat :=
  match s with
  | none => 0
  | some p => p.key.free

def primalCutRank (n : Nat) (rs : System) (before after : FormCNF) : Nat :=
  n+nullity n (prefixKernel n rs (before++after))-
    (nullity n (prefixKernel n rs before)+nullity n (suffixKernel n after))

theorem primal_cut_rank {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after) :
    primalCutRank n rs before after=cutRank n rs before after := by
  obtain ⟨p,ep,hp,eqp⟩ := prefix_exists hr hb
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists ha
  obtain ⟨b,eb,hbv,eqb⟩ := boundary_exists hp hq
  obtain ⟨t,et,ht,eqt⟩ := prefix_exists hr (before:=before++after)
    (fun c hc l hl => (List.mem_append.mp hc).elim (fun h => hb c h l hl) (fun h => ha c h l hl))
  have zp := (eqp _ (by simp)).mpr (prefix_zero n rs before)
  have zq := (eqq _ (by simp)).mpr (prefix_zero n [] after)
  have joint : Equiv n t.basis (p.basis++q.basis) := by
    intro a len
    rw [eqt a len,prefix_append,model_append,model_append,eqp a len,eqq a len]
  have dim := boundary_dimension_identity hp hq hbv ht zp zq eqb joint
  simp [primalCutRank,cutRank,cutBoundary,ep,eq,eb,et,nullity]
  omega

theorem primal_cut_bound {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after) :
    (cutState n rs before after).length≤2^primalCutRank n rs before after := by
  rw [primal_cut_rank hr hb ha]
  exact cut_rank_bound hr hb ha

end PvsNP.CNF.Affine.Fourier
