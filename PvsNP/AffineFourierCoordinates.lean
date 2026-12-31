import PvsNP.AffineFourierPrimalGreedy

/-! Coordinate-only systems expose the boundary dimension as the
number of shared active coordinates. No full Boolean cube is needed
to compute the number; the cube is used only in the proof. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr total_mul)

def coordinateRows : Bits → System
  | [] => []
  | b::bs =>
    (if b then [(true::List.replicate bs.length false,false)] else [])++
      (coordinateRows bs).map fun r => (false::r.1,false)

def coordinateTest : Bits → Bits → Bool
  | b::bs,a::as => (!(b && a)) && coordinateTest bs as
  | _,_ => true

theorem coordinate_rhs {active : Bits} {r : Row} (hr : r∈coordinateRows active) : r.2=false := by
  cases active with
  | nil => contradiction
  | cons c cs =>
    rcases List.mem_append.mp hr with hr | hr
    · cases c <;> simp at hr
      exact congrArg Prod.snd hr
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      rfl

theorem coordinate_cons (b : Bool) (bs : Bits) (a : Bool) (as : Bits) :
    Model (coordinateRows (b::bs)) (a::as) ↔
      (b=true → a=false) ∧ Model (coordinateRows bs) as := by
  rw [coordinateRows,model_append]
  constructor
  · rintro ⟨head,tail⟩
    refine ⟨?_,?_⟩
    · intro h
      subst b
      have q := head (true::List.replicate bs.length false,false) (by simp)
      simpa [Holds,dot,zero_replicate_dot] using q
    · intro r hr
      have q := tail (false::r.1,false) (List.mem_map.mpr ⟨r,hr,rfl⟩)
      simpa [Holds,dot,coordinate_rhs hr] using q
  · rintro ⟨head,tail⟩
    constructor
    · intro r hr
      cases b with
      | false => contradiction
      | true =>
        have eq : r=(true::List.replicate bs.length false,false) := by simpa using hr
        subst r
        simp [Holds,dot,zero_replicate_dot,head rfl]
    · intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      have h := tail u hu
      simpa [Holds,dot,coordinate_rhs hu] using h


theorem coordinate_test_exact {active a : Bits} (len : a.length=active.length) :
    coordinateTest active a=true ↔ Model (coordinateRows active) a := by
  induction active generalizing a with
  | nil => have e : a=[] := List.length_eq_zero_iff.mp len; subst a; simp [coordinateTest,coordinateRows,Model]
  | cons b bs ih =>
    cases a with
    | nil => simp at len
    | cons a as =>
      rw [coordinateTest,Bool.and_eq_true,coordinate_cons,ih (by simpa using len)]
      cases b <;> cases a <;> simp

theorem coordinate_total (active : Bits) :
    total active.length (fun a => indicator (coordinateTest active a))=(2:Int)^(active.count false) := by
  induction active with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,total,coordinateTest]
    cases b with
    | false =>
      simp only [Bool.false_and,Bool.not_false,Bool.true_and,ih,List.count_cons,beq_self_eq_true,ite_true,Int.pow_succ]
      omega
    | true =>
      simp only [Bool.and_false,Bool.and_true,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and]
      rw [ih]
      simp only [indicator]
      rw [total_const]
      simp

theorem coordinate_bounded (active : Bits) : Bounded active.length (coordinateRows active) := by
  induction active with
  | nil => intro r hr; contradiction
  | cons b bs ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · cases b <;> simp at hr
      subst r
      simp
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      exact Nat.succ_le_succ (ih u hu)

theorem coordinate_zero (active : Bits) :
    Model (coordinateRows active) (List.replicate active.length false) := by
  induction active with
  | nil => intro r hr; contradiction
  | cons b bs ih =>
    rw [List.length_cons,List.replicate_succ,coordinate_cons]
    exact ⟨fun _ => rfl,ih⟩

theorem coordinate_nullity {active : Bits} {s : Space}
    (e : normalizeSpace active.length (coordinateRows active)=some s) :
    s.key.free=active.count false := by
  obtain ⟨hs,eq,_⟩ := normalize_space_valid (coordinate_bounded active) e
  have h : total active.length (fun a => indicator (systemTest s.basis a))=
      total active.length (fun a => indicator (coordinateTest active a)) := by
    apply total_congr
    intro a len
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [system_test_exact,eq a len,coordinate_test_exact len]
  rw [total_space hs,coordinate_total] at h
  have en : (2:Nat)^s.key.free=2^(active.count false) := by exact_mod_cast h
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq en)
  have ge := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq en.symm)
  omega

theorem coordinate_exists (active : Bits) :
    ∃ s,normalizeSpace active.length (coordinateRows active)=some s ∧
      s.Valid active.length ∧ Equiv active.length s.basis (coordinateRows active) := by
  cases e : normalizeSpace active.length (coordinateRows active) with
  | none => exact False.elim (normalize_space_none (coordinate_bounded active) e _
      (by simp) (coordinate_zero active))
  | some s =>
    obtain ⟨hv,eq,_⟩ := normalize_space_valid (coordinate_bounded active) e
    exact ⟨s,rfl,hv,eq⟩

def unionFlags : Bits → Bits → Bits
  | a::as,b::bs => (a||b)::unionFlags as bs
  | _,_ => []

def sharedFlags : Bits → Bits → Bits
  | a::as,b::bs => (a&&b)::sharedFlags as bs
  | _,_ => []

theorem union_width {a b : Bits} (h : a.length=b.length) :
    (unionFlags a b).length=a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs => simp [unionFlags,ih (by simpa using h)]

theorem coordinate_union {a b w : Bits} (len : a.length=b.length)
    (wl : w.length=a.length) :
    Model (coordinateRows (unionFlags a b)) w ↔
      Model (coordinateRows a) w ∧ Model (coordinateRows b) w := by
  induction a generalizing b w with
  | nil =>
    have e : b=[] := List.length_eq_zero_iff.mp len.symm
    subst b
    simp [unionFlags]
  | cons a as ih =>
    cases b with
    | nil => simp at len
    | cons b bs =>
      cases w with
      | nil => simp at wl
      | cons x xs =>
        rw [unionFlags,coordinate_cons,coordinate_cons,coordinate_cons,
          ih (by simpa using len) (by simpa using wl)]
        cases a <;> cases b <;> cases x <;> simp

theorem shared_count {a b : Bits} (h : a.length=b.length) :
    (sharedFlags a b).count true+a.count false+b.count false=
      a.length+(unionFlags a b).count false := by
  induction a generalizing b with
  | nil =>
    have e : b=[] := List.length_eq_zero_iff.mp h.symm
    subst b
    rfl
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have q := ih (by simpa using h : as.length=bs.length)
      cases a <;> cases b <;> simp [sharedFlags,unionFlags] <;> omega

theorem coordinateRows_units (n : Nat) (p : Bits → Bool) :
    coordinateRows ((unitSeeds n).map p)=
      ((unitSeeds n).filter p).map (fun s => (s,false)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [unitSeeds,List.map_cons,List.map_map,Function.comp_def,coordinateRows,List.length_map,
      unit_seeds_length]
    rw [ih]
    cases e : p (true::List.replicate n false) <;>
      simp [e,List.filter_map,List.map_map,Function.comp_def]

def flags (n : Nat) (f : FormCNF) : Bits :=
  (unitSeeds n).map fun s => (homogeneous f).contains (s,false)

theorem flags_width (n : Nat) (f : FormCNF) : (flags n f).length=n := by
  simp [flags,unit_seeds_length]

def CoordinateFormula (n : Nat) (f : FormCNF) : Prop :=
    ∀ r∈homogeneous f,r.1∈unitSeeds n

theorem flags_model {n : Nat} {f : FormCNF} (h : CoordinateFormula n f) (w : Bits) :
    Model (coordinateRows (flags n f)) w ↔ Model (homogeneous f) w := by
  rw [flags,coordinateRows_units]
  constructor
  · intro m r hr
    have zero : r.2=false := by
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
      rfl
    have eq : (r.1,false)=r := by cases r; simp_all
    apply m r
    apply List.mem_map.mpr
    refine ⟨r.1,List.mem_filter.mpr ⟨h r hr,?_⟩,eq⟩
    simpa [eq] using hr
  · intro m r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact m _ (List.contains_iff_mem.mp (List.mem_filter.mp hs).2)

theorem coordinate_formula_bounded {n : Nat} {f : FormCNF} (h : CoordinateFormula n f) :
    FormBounded n f := by
  intro c hc l hl
  exact Nat.le_of_eq (unit_seed_width (h (l.1.1,false)
    (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)))

theorem flags_nullity {n : Nat} {f : FormCNF} (h : CoordinateFormula n f) :
    nullity n (suffixKernel n f)=(flags n f).count false := by
  obtain ⟨p,ep,hp,eqp⟩ := suffix_exists (coordinate_formula_bounded h)
  obtain ⟨s,es,hs,eqs⟩ := coordinate_exists (flags n f)
  have fw := flags_width n f
  have hv : s.Valid n := fw ▸ hs
  have eq : Equiv n p.basis s.basis := by
    intro a len
    rw [eqp a len,eqs a (len.trans fw.symm),flags_model h]
  have k := (canonical_iff hp.1 hv.1).mpr eq
  rw [hp.2,hv.2] at k
  have sk := Option.some.inj k
  simp [ep,nullity,sk,coordinate_nullity es]

theorem flags_append (n : Nat) (f g : FormCNF) :
    flags n (f++g)=unionFlags (flags n f) (flags n g) := by
  rw [flags,homogeneous_append]
  unfold flags
  induction unitSeeds n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,unionFlags,ih]
    simp

theorem coordinate_append {n : Nat} {f g : FormCNF}
    (hf : CoordinateFormula n f) (hg : CoordinateFormula n g) :
    CoordinateFormula n (f++g) := by
  intro r hr
  rw [homogeneous_append] at hr
  exact (List.mem_append.mp hr).elim (hf r) (hg r)

/-- On ordinary coordinate clauses the exact dimension equals the
number of coordinates occurring on both sides of the cut. -/
theorem coordinate_cut_rank {n : Nat} {f g : FormCNF}
    (hf : CoordinateFormula n f) (hg : CoordinateFormula n g) :
    cutRank n [] f g=(sharedFlags (flags n f) (flags n g)).count true := by
  rw [←primal_cut_rank (rs:=[]) (by intro r hr; contradiction)
    (coordinate_formula_bounded hf) (coordinate_formula_bounded hg)]
  unfold primalCutRank
  change n+nullity n (suffixKernel n (f++g))-
    (nullity n (suffixKernel n f)+nullity n (suffixKernel n g))=_
  rw [flags_nullity (coordinate_append hf hg),flags_nullity hf,flags_nullity hg,flags_append]
  have h := shared_count ((flags_width n f).trans (flags_width n g).symm)
  rw [flags_width] at h
  omega

end PvsNP.CNF.Affine.Fourier
