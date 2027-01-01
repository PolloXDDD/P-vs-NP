import PvsNP.BooleanClosureHypergraph

/-! Explicit unsatisfiable simple uniform hypergraphs at every
width >= 2. Replace each old width-d clause C by d+1 clauses
C ∨ z_i and one clause ∨ ¬z_i over a private block of d+1
fresh variables. Any satisfying assignment must satisfy C.
The new variable supports are all distinct. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure

def Shape (n d : Nat) (f : Formula) : Prop :=
  ∀ c∈f,c.length=d ∧ (c.map Literal.index).Nodup ∧ ∀ l∈c,l.index<n

def guardClause (d base : Nat) : Clause :=
  (List.range (d+1)).map fun i => ⟨base+i,false⟩

def gadget (d base : Nat) (c : Clause) : Formula :=
  ((List.range (d+1)).map fun i => c++[⟨base+i,true⟩])++[guardClause d base]

def liftWidth (d : Nat) : Nat → Formula → Formula
  | _,[] => []
  | base,c::cs => gadget d base c++liftWidth d (base+d+1) cs

theorem gadget_forces {d base : Nat} {c : Clause} {a : Nat → Bool}
    (sat : ∀ p∈gadget d base c,∃ l∈p,a l.index=l.positive) : ∃ l∈c,a l.index=l.positive := by
  apply Classical.byContradiction
  intro no
  have ones (i : Nat) (hi : i<d+1) : a (base+i)=true := by
    obtain ⟨l,hl,e⟩ := sat (c++[⟨base+i,true⟩]) (List.mem_append_left _
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    rcases List.mem_append.mp hl with h|h
    · exact False.elim (no ⟨l,h,e⟩)
    · have eq : l=⟨base+i,true⟩ := by simpa using h
      simpa [eq] using e
  obtain ⟨l,hl,e⟩ := sat (guardClause d base) (List.mem_append_right _ (by simp))
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  have q := ones i (List.mem_range.mp hi)
  exact Bool.noConfusion (q.symm.trans e)

theorem lift_forces {d base : Nat} {f : Formula} (h : Satisfiable (liftWidth d base f)) :
    Satisfiable f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  induction f generalizing base with
  | nil => simp
  | cons c cs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact gadget_forces (fun q hq => ha q (List.mem_append_left _ hq))
    · exact ih (fun q hq => ha q (List.mem_append_right _ hq)) p hp

theorem guard_indices (d base : Nat) :
    (guardClause d base).map Literal.index=(List.range (d+1)).map (base+·) := by
  simp [guardClause,List.map_map,Function.comp_def]

theorem guard_nodup (d base : Nat) : ((guardClause d base).map Literal.index).Nodup := by
  rw [guard_indices,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp ?_ (List.nodup_range)
  intro i j ne eq
  exact ne (Nat.add_left_cancel eq)

theorem guard_mem {d base : Nat} {l : Literal} (h : l∈guardClause d base) :
    base≤l.index ∧ l.index<base+d+1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have il := List.mem_range.mp hi
  simp
  omega

theorem gadget_shape {old d base upper : Nat} {c : Clause}
    (width : c.length=d) (nd : (c.map Literal.index).Nodup)
    (bd : ∀ l∈c,l.index<old) (fresh : old≤base) (up : base+d+1≤upper) :
    Shape upper (d+1) (gadget d base c) := by
  intro p hp
  rcases List.mem_append.mp hp with hm|hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have il := List.mem_range.mp hi
    refine ⟨by simp [width],?_,?_⟩
    · rw [List.map_append,List.map_cons,List.map_nil,List.nodup_append]
      refine ⟨nd,by simp,?_⟩
      intro x hx y hy eq
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
      have b := bd l hl
      have ey : y=base+i := by simpa using hy
      omega
    · intro l hl
      rcases List.mem_append.mp hl with h|h
      · have b := bd l h
        omega
      · have eq : l=⟨base+i,true⟩ := by simpa using h
        simp [eq]
        omega
  · have eq : p=guardClause d base := by simpa using hm
    subst p
    exact ⟨by simp [guardClause],guard_nodup _ _,fun l hl => Nat.lt_of_lt_of_le (guard_mem hl).2 up⟩

theorem gadget_marker {d base : Nat} {c p : Clause} (h : p∈gadget d base c) :
    ∃ l∈p,base≤l.index ∧ l.index<base+d+1 := by
  rcases List.mem_append.mp h with hm|hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨⟨base+i,true⟩,by simp,by simp,by have q := List.mem_range.mp hi; simp; omega⟩
  · have e : p=guardClause d base := by simpa using hm
    subst p
    refine ⟨⟨base,false⟩,List.mem_map.mpr ⟨0,by simp,rfl⟩,by simp,by simp; omega⟩

theorem gadget_avoid {old d base : Nat} {c p : Clause}
    (bd : ∀ l∈c,l.index<old) (hp : p∈gadget d base c) :
    ∀ l∈p,l.index<old ∨ base≤l.index := by
  intro l hl
  rcases List.mem_append.mp hp with hm|hm
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hl with h|h
    · exact Or.inl (bd l h)
    · have eq : l=⟨base+i,true⟩ := by simpa using h
      exact Or.inr (by simp [eq])
  · have eq : p=guardClause d base := by simpa using hm
    exact Or.inr (guard_mem (eq ▸ hl)).1

theorem lift_avoid {old d base : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded old f) (p : Clause) (hp : p∈liftWidth d base f) :
    ∀ l∈p,l.index<old ∨ base≤l.index := by
  induction f generalizing base with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_append.mp hp with h|h
    · exact gadget_avoid (bd c (by simp)) h
    · intro l hl
      have e := ih (fun c hc => bd c (by simp [hc])) h l hl
      exact e.imp id (by omega)

theorem gadget_keys_nodup {old d base upper : Nat} {c : Clause}
    (pos : 0<d) (width : c.length=d) (bd : ∀ l∈c,l.index<old)
    (fresh : old≤base) (up : base+d+1≤upper) :
    ((gadget d base c).map (hyperKey upper)).Nodup := by
  unfold gadget
  rw [List.map_append,List.map_map,List.map_cons,List.map_nil,List.nodup_append]
  refine ⟨?_,by simp,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j hi hj ne eq
    have il := List.mem_range.mp hi
    have jl := List.mem_range.mp hj
    have lt : base+i<upper := by omega
    have e := (index_mask_mem_eq eq lt).mp
      (by simp : base+i∈(c++[(⟨base+i,true⟩ : Literal)]).map Literal.index)
    rw [List.map_append] at e
    rcases List.mem_append.mp e with h|h
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
      have b := bd l hl
      omega
    · simp at h
      omega
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have be : b=hyperKey upper (guardClause d base) := by simpa using hb
    rw [be] at eq
    have nonempty : c≠[] := by intro z; simp [z] at width; omega
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil c nonempty
    have lt := bd l hl
    have mem : l.index∈(c++[(⟨base+i,true⟩ : Literal)]).map Literal.index :=
      List.mem_map.mpr ⟨l,List.mem_append_left _ hl,rfl⟩
    have h := (index_mask_mem_eq eq (by omega : l.index<upper)).mp mem
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    have ge := guard_mem hx
    omega

theorem lift_simple {old d base upper : Nat} {f : Formula}
    (pos : 0<d) (shape : Shape old d f) (fresh : old≤base)
    (up : base+(d+1)*f.length≤upper) :
    UniformSimple upper (d+1) (liftWidth d base f) := by
  induction f generalizing base with
  | nil => exact ⟨by simp [liftWidth],by simp [liftWidth]⟩
  | cons c cs ih =>
    have b := shape c (by simp)
    have bound : base+d+1≤upper := by
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at up
      omega
    have tailUp : base+d+1+(d+1)*cs.length≤upper := by
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at up
      omega
    have shapeTail : Shape old d cs := fun q hq => shape q (by simp [hq])
    have tail := ih shapeTail (by omega) tailUp
    have gshape := gadget_shape b.1 b.2.1 b.2.2 fresh bound
    refine ⟨?_,?_⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (gshape p) (tail.1 p)
    · rw [liftWidth,List.map_append,List.nodup_append]
      refine ⟨gadget_keys_nodup pos b.1 b.2.2 fresh bound,tail.2,?_⟩
      intro a ha b hb eq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      obtain ⟨l,hl,ge,lt⟩ := gadget_marker hp
      have mem : l.index∈p.map Literal.index := List.mem_map.mpr ⟨l,hl,rfl⟩
      have inq := (index_mask_mem_eq eq (by omega : l.index<upper)).mp mem
      obtain ⟨x,hx,ex⟩ := List.mem_map.mp inq
      have no := lift_avoid (fun c hc => (shapeTail c hc).2.2) q hq x hx
      rcases no with h|h <;> omega

def family : Nat → Nat × Formula
  | 0 => (1,[[⟨0,true⟩],[⟨0,false⟩]])
  | k+1 =>
    let (n,f) := family k
    (n+(k+2)*f.length,liftWidth (k+1) n f)

theorem family_shape (k : Nat) : Shape (family k).1 (k+1) (family k).2 := by
  induction k with
  | zero =>
    intro c hc
    simp [family] at hc
    rcases hc with rfl|rfl <;> simp [family]
  | succ k ih =>
    cases e : family k with
    | mk n f =>
      rw [e] at ih
      rw [family,e]
      exact (lift_simple (by omega : 0<k+1) ih (Nat.le_refl n)
        (by simp : n+(k+1+1)*f.length≤n+(k+2)*f.length)).1

theorem family_simple (k : Nat) : UniformSimple (family (k+1)).1 (k+2) (family (k+1)).2 := by
  have shape := family_shape k
  cases e : family k with
  | mk n f =>
    rw [e] at shape
    rw [family,e]
    exact lift_simple (by omega : 0<k+1) shape (Nat.le_refl n)
      (by simp : n+(k+1+1)*f.length≤n+(k+2)*f.length)

theorem family_unsat (k : Nat) : ¬ Satisfiable (family k).2 := by
  induction k with
  | zero =>
    rintro ⟨a,h⟩
    obtain ⟨l,hl,e⟩ := h [⟨0,true⟩] (by simp [family])
    obtain ⟨l',hl',e'⟩ := h [⟨0,false⟩] (by simp [family])
    simp at hl hl'
    rw [hl] at e
    rw [hl'] at e'
    exact Bool.noConfusion (e.symm.trans e')
  | succ k ih =>
    cases e : family k with
    | mk n f =>
      rw [e] at ih
      rw [family,e]
      intro sat
      exact ih (lift_forces sat)

theorem every_width_obstruction (k : Nat) :
    ¬ Satisfiable (family (k+1)).2 ∧
      ¬ ∃ ss,Calculus.verify (family (k+1)).1 (k+2) (family (k+1)).2 ss=true :=
  ⟨family_unsat _,uniform_simple_no_refutation (family_simple k) (by omega)⟩

theorem gadget_count (d base : Nat) (c : Clause) :
    (gadget d base c).length=d+2 := by simp [gadget]

theorem lift_count (d base : Nat) (f : Formula) :
    (liftWidth d base f).length=(d+2)*f.length := by
  induction f generalizing base with
  | nil => simp [liftWidth]
  | cons c cs ih => simp [liftWidth,gadget_count,ih,Nat.mul_add]; omega

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem family_count (k : Nat) : (family k).2.length=factorial (k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases e : family k with
    | mk n f =>
      rw [e] at ih
      rw [family,e]
      change (liftWidth (k+1) n f).length=factorial (k+1+2)
      rw [lift_count]
      change f.length=factorial (k+2) at ih
      rw [ih]
      change (k+1+2)*factorial (k+2)=(k+1+2)*factorial (k+1+1)
      rw [show k+1+1=k+2 by omega]

theorem family_variables (k : Nat) : (family k).1+1=(family k).2.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases e : family k with
    | mk n f =>
      rw [e] at ih
      rw [family,e]
      change n+(k+2)*f.length+1=(liftWidth (k+1) n f).length
      rw [lift_count]
      change n+1=f.length at ih
      simp only [Nat.add_mul,Nat.one_mul]
      omega

theorem every_width_lower_bound (k d : Nat) (le : d≤k+2) :
    ¬ ∃ ss,Calculus.verify (family (k+1)).1 d (family (k+1)).2 ss=true := by
  rintro ⟨ss,ok⟩
  exact (every_width_obstruction k).2 ⟨ss,verify_mono le ok⟩

theorem every_width_full_refutation (k : Nat) :
    ∃ ss,Calculus.verify (family (k+1)).1 (family (k+1)).1 (family (k+1)).2 ss=true := by
  have h := family_simple k
  have bd : BooleanPolynomial.Bounded (family (k+1)).1 (family (k+1)).2 :=
    fun c hc => (h.1 c hc).2.2
  obtain ⟨ss,proof⟩ := (exported_full_iff bd).mpr (family_unsat _)
  exact ⟨ss,export_verified proof⟩

theorem width_cap_incomplete (d : Nat) (hd : 2≤d) :
    ∃ n f, UniformSimple n d f ∧ ¬ Satisfiable f ∧
      ¬ ∃ ss,Calculus.verify n d f ss=true := by
  let k := d-2
  have e : k+2=d := by dsimp [k]; omega
  refine ⟨(family (k+1)).1,(family (k+1)).2,?_,family_unsat _,?_⟩
  · rw [←e]
    exact family_simple k
  · rw [←e]
    exact (every_width_obstruction k).2

theorem width_three_incomplete :
    ∃ n f, UniformSimple n 3 f ∧ ¬ Satisfiable f ∧
      ¬ ∃ ss,Calculus.verify n 3 f ss=true :=
  width_cap_incomplete 3 (by decide)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
