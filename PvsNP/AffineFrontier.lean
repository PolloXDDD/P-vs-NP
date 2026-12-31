import PvsNP.AffineIntersection

/-! Signed inclusion-exclusion on affine intersection spaces.
Canonical keys identify all equal solution sets, not just equal
syntactic row lists. Merge coefficients and delete zero weights. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and total total_add total_mul)

abbrev Entry := Space × Int
abbrev State := List Entry

def Valid (n : Nat) (s : State) : Prop := ∀ t∈s,t.1.Valid n

def entryValue (t : Entry) (a : Bits) : Int :=
  t.2*indicator (systemTest t.1.basis a)

def value : State → Bits → Int
  | [],_ => 0
  | t::ts,a => entryValue t a+value ts a

theorem value_append (s t : State) (a : Bits) :
    value (s++t) a=value s a+value t a := by
  induction s with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append,value,ih]; omega

theorem same_test {n : Nat} {s t : Space} {a : Bits}
    (hs : s.Valid n) (ht : t.Valid n) (e : s.key=t.key) (len : a.length=n) :
    systemTest s.basis a=systemTest t.basis a := by
  apply Bool.eq_iff_iff.mpr
  simp only [system_test_exact]
  exact valid_same hs ht e a len

def insert (t : Entry) : State → State
  | [] => [t]
  | u::us =>
    if u.1.key=t.1.key then (u.1,u.2+t.2)::us
    else u::insert t us

theorem insert_valid {n : Nat} {t : Entry} {s : State}
    (ht : t.1.Valid n) (h : Valid n s) : Valid n (insert t s) := by
  induction s with
  | nil =>
    intro v hv
    have e : v=t := by simpa [insert] using hv
    subst v
    exact ht
  | cons u us ih =>
    intro v hv
    simp only [insert] at hv
    split at hv
    · rcases List.mem_cons.mp hv with rfl | hm
      · exact h u (by simp)
      · exact h v (by simp [hm])
    · rcases List.mem_cons.mp hv with rfl | hm
      · exact h v (by simp)
      · exact ih (fun x hx => h x (by simp [hx])) v hm

theorem insert_value {n : Nat} {t : Entry} {s : State} {a : Bits}
    (ht : t.1.Valid n) (h : Valid n s) (len : a.length=n) :
    value (insert t s) a=entryValue t a+value s a := by
  induction s with
  | nil => simp [insert,value]
  | cons u us ih =>
    unfold insert
    split
    next e =>
      have eq := same_test (h u (by simp)) ht e len
      simp only [value,entryValue,Int.add_mul,eq]
      omega
    next ne =>
      simp only [value,ih (fun x hx => h x (by simp [hx]))]
      omega

def consolidate : State → State
  | [] => []
  | t::ts => insert t (consolidate ts)

theorem consolidate_valid {n : Nat} {s : State} (h : Valid n s) :
    Valid n (consolidate s) := by
  induction s with
  | nil => exact h
  | cons t ts ih =>
    exact insert_valid (h t (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem consolidate_value {n : Nat} {s : State} {a : Bits}
    (h : Valid n s) (len : a.length=n) : value (consolidate s) a=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    have tail : Valid n ts := fun x hx => h x (by simp [hx])
    rw [consolidate,insert_value (h t (by simp)) (consolidate_valid tail) len,ih tail,value]

def nonzero (t : Entry) : Bool := t.2!=0

def compact (s : State) : State := (consolidate s).filter nonzero

theorem compact_valid {n : Nat} {s : State} (h : Valid n s) : Valid n (compact s) :=
  fun t ht => consolidate_valid h t (List.mem_filter.mp ht).1

theorem filter_value (s : State) (a : Bits) : value (s.filter nonzero) a=value s a := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    cases e : nonzero t
    · have z : t.2=0 := by simpa [nonzero] using e
      simp [e,value,ih,entryValue,z]
    · simp [e,value,ih]

theorem compact_value {n : Nat} {s : State} {a : Bits}
    (h : Valid n s) (len : a.length=n) : value (compact s) a=value s a := by
  rw [compact,filter_value,consolidate_value h len]

def branch (n : Nat) (rs : System) (t : Entry) : State :=
  match intersect n t.1 rs with
  | none => [t]
  | some s => [t,(s,-t.2)]

theorem branch_valid {n : Nat} {rs : System} {t : Entry}
    (ht : t.1.Valid n) (hr : Bounded n rs) : Valid n (branch n rs t) := by
  unfold branch
  cases e : intersect n t.1 rs with
  | none =>
    intro u hu
    have eq : u=t := by simpa using hu
    subst u
    exact ht
  | some s =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · have eq : u=(s,-t.2) := by simpa using hu
      subst u
      exact intersect_valid ht hr e

theorem branch_value {n : Nat} {rs : System} {t : Entry} {a : Bits}
    (ht : t.1.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    value (branch n rs t) a=entryValue t a*indicator (!systemTest rs a) := by
  have ex := intersect_exact ht hr len
  unfold branch
  cases e : intersect n t.1 rs with
  | none =>
    rw [e] at ex
    change false=(systemTest t.1.basis a && systemTest rs a) at ex
    cases es : systemTest t.1.basis a <;> cases er : systemTest rs a <;>
      simp_all [value,entryValue,indicator]
  | some s =>
    rw [e] at ex
    change systemTest s.basis a=(systemTest t.1.basis a && systemTest rs a) at ex
    simp only [value,entryValue,Int.add_zero,ex]
    cases systemTest t.1.basis a <;> cases systemTest rs a <;> simp [indicator] <;> omega

def expand (n : Nat) (rs : System) (s : State) : State :=
  s.flatMap (branch n rs)

theorem expand_valid {n : Nat} {rs : System} {s : State}
    (h : Valid n s) (hr : Bounded n rs) : Valid n (expand n rs s) := by
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  exact branch_valid (h u hu) hr t hm

theorem expand_value {n : Nat} {rs : System} {s : State} {a : Bits}
    (h : Valid n s) (hr : Bounded n rs) (len : a.length=n) :
    value (expand n rs s) a=value s a*indicator (!systemTest rs a) := by
  induction s with
  | nil => simp [expand,value]
  | cons t ts ih =>
    change value (branch n rs t++expand n rs ts) a=_
    rw [value_append,branch_value (h t (by simp)) hr len,
      ih (fun u hu => h u (by simp [hu])),value,Int.add_mul]

def step (n : Nat) (c : List FormLiteral) (s : State) : State :=
  compact (expand n (falseRows c) s)

theorem step_valid {n : Nat} {c : List FormLiteral} {s : State}
    (h : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) : Valid n (step n c s) :=
  compact_valid (expand_valid h (false_rows_bounded hc))

theorem step_value {n : Nat} {c : List FormLiteral} {s : State} {a : Bits}
    (h : Valid n s) (hc : ∀ l∈c,l.1.1.length≤n) (len : a.length=n) :
    value (step n c s) a=value s a*indicator (formClauseTest c a) := by
  unfold step
  have hr := false_rows_bounded hc
  rw [compact_value (expand_valid h hr) len,expand_value h hr len,false_rows_exact]
  simp

def iterate (n : Nat) : FormCNF → State → State
  | [],s => s
  | c::f,s => iterate n f (step n c s)

theorem iterate_valid {n : Nat} {f : FormCNF} {s : State}
    (hs : Valid n s) (hf : FormBounded n f) : Valid n (iterate n f s) := by
  induction f generalizing s with
  | nil => exact hs
  | cons c f ih =>
    exact ih (step_valid hs (fun l hl => hf c (by simp) l hl))
      (fun d hd l hl => hf d (by simp [hd]) l hl)

theorem iterate_value {n : Nat} {f : FormCNF} {s : State} {a : Bits}
    (hs : Valid n s) (hf : FormBounded n f) (len : a.length=n) :
    value (iterate n f s) a=value s a*indicator (testForms f a) := by
  induction f generalizing s with
  | nil => simp [iterate,testForms,indicator]
  | cons c f ih =>
    have hc : ∀ l∈c,l.1.1.length≤n := fun l hl => hf c (by simp) l hl
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    rw [iterate,ih (step_valid hs hc) ht,step_value hs hc len,Int.mul_assoc,←indicator_and]
    rfl

def initial (n : Nat) (rs : System) : State :=
  match normalizeSpace n rs with
  | none => []
  | some s => [(s,1)]

theorem initial_valid {n : Nat} {rs : System} (h : Bounded n rs) : Valid n (initial n rs) := by
  unfold initial
  cases e : normalizeSpace n rs with
  | none => intro t ht; contradiction
  | some s =>
    intro t ht
    have eq : t=(s,1) := by simpa using ht
    subst t
    exact (normalize_space_valid h e).1

theorem initial_value {n : Nat} {rs : System} {a : Bits}
    (h : Bounded n rs) (len : a.length=n) :
    value (initial n rs) a=indicator (systemTest rs a) := by
  unfold initial
  cases e : normalizeSpace n rs with
  | none =>
    have z : systemTest rs a=false := by
      apply Bool.eq_false_iff.mpr
      intro m
      exact normalize_space_none h e a len ((system_test_exact _ _).mp m)
    simp [value,z,indicator]
  | some s =>
    have eq : systemTest s.basis a=systemTest rs a := by
      apply Bool.eq_iff_iff.mpr
      simp only [system_test_exact]
      exact (normalize_space_valid h e).2.1 a len
    simp [value,entryValue,eq]

def scalar : State → Int
  | [] => 0
  | t::ts => t.2*(2:Int)^t.1.key.free+scalar ts

theorem scalar_exact {n : Nat} {s : State} (h : Valid n s) :
    scalar s=total n (value s) := by
  induction s with
  | nil =>
    change 0=total n (fun _ => 0)
    induction n with
    | zero => rfl
    | succ n ih => have e := ih (by intro t ht; contradiction); simp [total,←e]
  | cons t ts ih =>
    have ht := h t (by simp)
    rw [scalar,ih (fun u hu => h u (by simp [hu]))]
    change _=total n (fun a => t.2*indicator (systemTest t.1.basis a)+value ts a)
    rw [total_add,total_mul,total_filter_length,←model_count_exact ht.1,space_model_count ht]
    rfl

theorem count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    scalar (iterate n f (initial n rs))=Int.ofNat (countForms n rs f) := by
  rw [scalar_exact (iterate_valid (initial_valid hr) hf),count_forms_exact hr hf]
  have e : total n (value (iterate n f (initial n rs))) =
      total n (fun a => indicator (systemTest rs a && testForms f a)) := by
    apply DecisionDiagram.Branching.CoverTable.Signed.total_congr
    intro a len
    rw [iterate_value (initial_valid hr) hf len,initial_value hr len,indicator_and]
  rw [e,total_filter_length]
  rfl

def count (n : Nat) (rs : System) (f : FormCNF) : Int :=
  scalar (iterate n f (initial n rs))

end PvsNP.CNF.Affine.Frontier
