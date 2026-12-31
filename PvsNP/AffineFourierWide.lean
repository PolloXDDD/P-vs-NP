import PvsNP.AffineFourierWork

/-! An explicit bad order for spectral contraction. Two copies of
the coordinate-unit clauses force the same unique assignment, yet
the first copy produces all 2^n frequencies and the suffix can
cancel every one. This is a representation lower bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient constant)
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr)

def zeroUnits (n : Nat) : FormCNF :=
  (unitSeeds n).map fun s => [((s,false),false)]

theorem zero_units_bounded (n : Nat) : FormBounded n (zeroUnits n) := by
  intro c hc l hl
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  have e : l=((s,false),false) := by simpa using hl
  subst l
  exact Nat.le_of_eq (unit_seed_width hs)

theorem zero_units_degree (n : Nat) : degree (zeroUnits n)=n := by
  have e : (zeroUnits n).map List.length=(unitSeeds n).map (fun _ => 1) := by
    simp [zeroUnits,List.map_map,Function.comp_def]
  unfold degree
  have h : ∀ ws : List Bits,(ws.map (fun _ => 1)).sum=ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [ih]; omega
  rw [e,h,unit_seeds_length]

theorem units_zero_word {n : Nat} {a : Bits}
    (len : a.length=n) (h : ∀ s∈unitSeeds n,dot s a=false) :
    a=List.replicate n false := by
  induction n generalizing a with
  | zero => exact List.length_eq_zero_iff.mp len
  | succ n ih =>
    cases a with
    | nil => simp at len
    | cons b bs =>
      have e := h (true::List.replicate n false) (by simp [unitSeeds])
      have z : b=false := by simpa [dot,zero_replicate_dot] using e
      have tail : ∀ s∈unitSeeds n,dot s bs=false := by
        intro s hs
        have eq := h (false::s) (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨s,hs,rfl⟩)))
        simpa [dot] using eq
      rw [List.replicate_succ,z,ih (by simpa using len) tail]

theorem zero_units_exact {n : Nat} {a : Bits} (len : a.length=n) :
    testForms (zeroUnits n) a=true ↔ a=List.replicate n false := by
  constructor
  · intro h
    apply units_zero_word len
    intro s hs
    have e := List.all_eq_true.mp h [((s,false),false)] (List.mem_map.mpr ⟨s,hs,rfl⟩)
    simpa [evalForm] using e
  · intro e
    subst a
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    simp [evalForm,dot_right_zero]

theorem suffix_all_modes {n : Nat} {pre : FormCNF}
    (h : FormBounded n pre) (s : Bits) :
    keep (suffixKernel n (pre++zeroUnits n)) s=true := by
  have bounded : FormBounded n (pre++zeroUnits n) := fun c hc =>
    (List.mem_append.mp hc).elim (h c) (zero_units_bounded n c)
  obtain ⟨p,e,hp,eq⟩ := suffix_exists bounded
  rw [e]
  apply (implied_row_iff hp).mpr
  intro a len m
  have mm := homogeneous_model ((eq a len).mp m)
  have z : a=List.replicate n false := units_zero_word len (by
    intro r hr
    exact mm [((r,false),false)] (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) ((r,false),false) (by simp))
  change dot s a=false
  rw [z,dot_right_zero]

theorem prune_all (p : Poly) (b : Bits → Bool) (h : ∀ s,b s=true) :
    prune b p=p := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp [prune,h] at ih ⊢

theorem wide_advance_eval {n : Nat} {pre : FormCNF}
    (h : FormBounded n pre) (p : Poly) (a : Bits) :
    eval a (advance n (zeroUnits n) pre p)=eval a p*eval a (formulaProduct n pre) := by
  induction pre generalizing p with
  | nil => simp [advance,formulaProduct,eval_constant]
  | cons c cs ih =>
    have ht : FormBounded n cs := fun d hd l hl => h d (by simp [hd]) l hl
    rw [advance,ih ht]
    unfold projectedStep
    rw [prune_all _ _ (suffix_all_modes ht),eval_mul,formulaProduct,eval_mul,Int.mul_assoc]

def wideState (n : Nat) : Poly := cutState n [] (zeroUnits n) (zeroUnits n)

theorem wide_eval {n : Nat} {a : Bits} (len : a.length=n) :
    eval a (wideState n)=if a=List.replicate n false then (2:Int)^n else 0 := by
  unfold wideState cutState
  rw [wide_advance_eval (zero_units_bounded n)]
  unfold startState
  rw [prune_all _ _ (suffix_all_modes (zero_units_bounded n)),rowProduct,eval_constant,Int.one_mul,
    formula_product_eval,zero_units_degree]
  by_cases e : a=List.replicate n false
  · rw [(zero_units_exact len).mpr e]
    simp [e,indicator]
  · have no := Bool.eq_false_iff.mpr (fun yes => e ((zero_units_exact len).mp yes))
    rw [no]
    simp [e,indicator]

theorem total_delta_zero (n : Nat) (c : Int) :
    total n (fun a => if a=List.replicate n false then c else 0)=c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hf : (fun a => if false::a=List.replicate (n+1) false then c else 0)=
        fun a => if a=List.replicate n false then c else 0 := by
      funext a
      simp [List.replicate_succ]
    have ht : (fun a => if true::a=List.replicate (n+1) false then c else 0)=fun _ => 0 := by
      funext a
      simp [List.replicate_succ]
    rw [total,hf,ht,ih,total_const]
    simp

theorem wide_coefficient {n : Nat} {s : Bits} (hs : s.length=n) :
    coefficient s (wideState n)=1 := by
  have fit : BooleanPolynomial.Fits n (wideState n) :=
    (advance_valid (after:=zeroUnits n) (zero_units_bounded n)
      (prune_fits (row_product_fits (rs:=[]) (by intro r h; contradiction)))
      (unique_prune (unique_row_product n []))).1
  have h := twisted_total hs fit
  have e : total n (fun a => chi s a*eval a (wideState n))=
      total n (fun a => if a=List.replicate n false then (2:Int)^n else 0) := by
    apply total_congr
    intro a len
    rw [wide_eval len]
    by_cases ea : a=List.replicate n false
    · rw [ea]
      simp [chi,phase,dot_right_zero]
    · simp [ea]
  rw [e,total_delta_zero] at h
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (show (0:Int)<2 by decide)))
  rw [Int.mul_one]
  exact h.symm

theorem wide_length (n : Nat) : (wideState n).length=2^n := by
  have fit : BooleanPolynomial.Fits n (wideState n) :=
    (advance_valid (after:=zeroUnits n) (zero_units_bounded n)
      (prune_fits (row_product_fits (rs:=[]) (by intro r h; contradiction)))
      (unique_prune (unique_row_product n []))).1
  have unique : BooleanPolynomial.Unique (wideState n) :=
    (advance_valid (after:=zeroUnits n) (zero_units_bounded n)
      (prune_fits (row_product_fits (rs:=[]) (by intro r h; contradiction)))
      (unique_prune (unique_row_product n []))).2
  have nd : ((wideState n).map Prod.fst).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr unique)
  have lower := (ParityProjection.words_nodup n).length_le_of_subset (l₂:=(wideState n).map Prod.fst) (by
    intro s hs
    apply Classical.byContradiction
    intro no
    have z := BooleanPolynomial.coefficient_absent (p:=wideState n) (s:=s) (by
      intro t ht eq
      apply no
      exact List.mem_map.mpr ⟨t,ht,eq⟩)
    rw [wide_coefficient (ParityProjection.word_length hs)] at z
    contradiction)
  have upper := nd.length_le_of_subset (l₂:=ParityProjection.words n) (by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [←fit t ht]
    exact InterfaceTable.mem_words _)
  simp only [ParityProjection.words_length,List.length_map] at lower upper
  omega


theorem wide_rank (n : Nat) : cutRank n [] (zeroUnits n) (zeroUnits n)=n := by
  have hr : Bounded n ([] : System) := by intro r h; contradiction
  have hf := zero_units_bounded n
  have h := cut_rank_bound hr hf hf
  change (wideState n).length≤_ at h
  rw [wide_length] at h
  exact Nat.le_antisymm (cut_rank_le hr hf hf)
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h)

theorem wide_input_trace (n : Nat) :
    (trace n (zeroUnits n++zeroUnits n) (startState n [] (zeroUnits n++zeroUnits n)))[n]?=
      some (wideState n) := by
  have len : (zeroUnits n).length=n := by simp [zeroUnits,unit_seeds_length]
  have h := input_trace_cut n [] (zeroUnits n) (zeroUnits n)
  rw [len] at h
  exact h

end PvsNP.CNF.Affine.Fourier
