import PvsNP.AffineExtract

/-! A single Gaussian pass creates a parametric description of all
solutions. A pivot consumes no independent bit; a free column consumes
one. The plan is reused for every candidate in a mixed CNF. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

inductive Plan where
  | done
  | free : Plan → Plan
  | pivot : Row → Plan → Plan
  deriving Repr

def Plan.freeCount : Plan → Nat
  | .done => 0
  | .free t => t.freeCount+1
  | .pivot _ t => t.freeCount

def Plan.width : Plan → Nat
  | .done => 0
  | .free t => t.width+1
  | .pivot _ t => t.width+1

def Plan.run : Plan → Bits → Bits
  | .done,_ => []
  | .free t,w => w.headD false::t.run w.tail
  | .pivot r t,w =>
    let a := t.run w
    Bool.xor r.2 (dot r.1.tail a)::a

theorem Plan.run_length (p : Plan) (w : Bits) : (p.run w).length=p.width := by
  induction p generalizing w with
  | done => rfl
  | free t ih => simp [Plan.run,Plan.width,ih]
  | pivot r t ih => simp [Plan.run,Plan.width,ih]

theorem Plan.free_le (p : Plan) : p.freeCount≤p.width := by
  induction p with
  | done => decide
  | free t ih => simp [Plan.freeCount,Plan.width,ih]
  | pivot r t ih => simp only [Plan.freeCount,Plan.width]; omega

def buildPlan : Nat → System → Option Plan
  | 0,rs => if rs.all (fun r => !r.2) then some .done else none
  | n+1,rs =>
    let p := select rs
    (buildPlan n (reduce rs p)).map fun t =>
      match p with
      | none => .free t
      | some r => .pivot r t

theorem plan_sound {n : Nat} {rs : System} {p : Plan}
    (h : Bounded n rs) (e : buildPlan n rs=some p) :
    p.width=n ∧ ∀ w,Model rs (p.run w) := by
  induction n generalizing rs p with
  | zero =>
    unfold buildPlan at e
    split at e
    next yes =>
      have eq := Option.some.inj e
      subst p
      refine ⟨rfl,?_⟩
      intro w r hr
      have rhs : r.2=false := by simpa using List.all_eq_true.mp yes r hr
      have l : r.1=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h r hr))
      simp [Holds,Plan.run,l,dot,rhs]
    next => contradiction
  | succ n ih =>
    unfold buildPlan at e
    cases ep : select rs with
    | none =>
      simp only [ep] at e
      cases et : buildPlan n (reduce rs none) with
      | none => simp [et] at e
      | some t =>
        simp only [et,Option.map_some,Option.some.injEq] at e
        subst p
        have q := ih (reduce_bounded h (by simp)) et
        exact ⟨by simp [Plan.width,q.1],
          fun w => (reduce_none_exact (no_pivot ep)).mp (q.2 w.tail)⟩
    | some r =>
      simp only [ep] at e
      cases et : buildPlan n (reduce rs (some r)) with
      | none => simp [et] at e
      | some t =>
        simp only [et,Option.map_some,Option.some.injEq] at e
        subst p
        have rp := selected ep
        have q := ih (reduce_bounded h (by intro z ez; exact Option.some.inj ez ▸ rp.1)) et
        exact ⟨by simp [Plan.width,q.1],
          fun w => (reduce_some_exact rp.2 (pivot_holds rp.2 (t.run w))).mp (q.2 w)⟩

theorem pivot_unique {r : Row} {b : Bool} {a : Bits}
    (h : head r=true) (m : Holds r (b::a)) : b=Bool.xor r.2 (dot r.1.tail a) := by
  unfold Holds at m
  rw [dot_cons] at m
  change r.1.headD false=true at h
  rw [h] at m
  cases b <;> cases e : r.2 <;> cases d : dot r.1.tail a <;> simp_all

theorem plan_complete {n : Nat} {rs : System} {a : Bits}
    (h : Bounded n rs) (len : a.length=n) (m : Model rs a) :
    ∃ p w,buildPlan n rs=some p ∧ w.length=p.freeCount ∧ p.run w=a := by
  induction n generalizing rs a with
  | zero =>
    have l := List.length_eq_zero_iff.mp len
    subst a
    have all : rs.all (fun r => !r.2)=true := by
      apply List.all_eq_true.mpr
      intro r hr
      have t := m r hr
      have l : r.1=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h r hr))
      simpa [Holds,dot,l] using t.symm
    exact ⟨.done,[],by simp [buildPlan,all,Plan.freeCount,Plan.run]⟩
  | succ n ih =>
    cases a with
    | nil => simp at len
    | cons b a =>
      have al : a.length=n := by simpa using len
      cases ep : select rs with
      | none =>
        obtain ⟨t,w,et,wl,run⟩ := ih (reduce_bounded h (by simp)) al ((reduce_none_exact (no_pivot ep)).mpr m)
        exact ⟨.free t,b::w,by simp [buildPlan,ep,et,Plan.freeCount,wl,Plan.run,run]⟩
      | some r =>
        have rp := selected ep
        obtain ⟨t,w,et,wl,run⟩ := ih (reduce_bounded h (by intro z ez; exact Option.some.inj ez ▸ rp.1)) al
          ((reduce_some_exact rp.2 (m r rp.1)).mpr m)
        have bb := pivot_unique rp.2 (m r rp.1)
        exact ⟨.pivot r t,w,by simp [buildPlan,ep,et,Plan.freeCount,wl,Plan.run,run,←bb]⟩

theorem plan_covers {n : Nat} {rs : System} {a : Bits} {p : Plan}
    (h : Bounded n rs) (len : a.length=n) (m : Model rs a)
    (e : buildPlan n rs=some p) : ∃ w,w.length=p.freeCount ∧ p.run w=a := by
  obtain ⟨q,w,eq,wl,run⟩ := plan_complete h len m
  rw [e] at eq
  have e' := Option.some.inj eq
  subst q
  exact ⟨w,wl,run⟩

theorem plan_inconsistent {n : Nat} {rs : System} {a : Bits}
    (h : Bounded n rs) (len : a.length=n) (m : Model rs a) :
    buildPlan n rs≠none := by
  obtain ⟨p,w,e,wl,run⟩ := plan_complete h len m
  rw [e]
  simp

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

theorem Plan.run_injective {p : Plan} {u v : Bits}
    (hu : u.length=p.freeCount) (hv : v.length=p.freeCount)
    (h : p.run u=p.run v) : u=v := by
  induction p generalizing u v with
  | done =>
    have e := List.length_eq_zero_iff.mp hu
    have e' := List.length_eq_zero_iff.mp hv
    rw [e,e']
  | free t ih =>
    cases u with
    | nil => simp [Plan.freeCount] at hu
    | cons b u =>
      cases v with
      | nil => simp [Plan.freeCount] at hv
      | cons c v =>
        have eq : b=c ∧ t.run u=t.run v := by simpa [Plan.run] using h
        have tail := ih (by simpa [Plan.freeCount] using hu) (by simpa [Plan.freeCount] using hv) eq.2
        rw [eq.1,tail]
  | pivot r t ih =>
    have e : t.run u=t.run v := (List.cons.inj h).2
    exact ih hu hv e

def solutionWords (p : Plan) : List Bits :=
  (ParityProjection.words p.freeCount).map p.run

theorem solution_words_length (p : Plan) : (solutionWords p).length=2^p.freeCount := by
  simp [solutionWords,ParityProjection.words_length]

theorem solution_words_nodup (p : Plan) : (solutionWords p).Nodup := by
  unfold solutionWords
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (ParityProjection.words_nodup p.freeCount).imp_of_mem
  intro u v hu hv ne eq
  exact ne (Plan.run_injective (ParityProjection.word_length hu) (ParityProjection.word_length hv) eq)

theorem solution_words_exact {n : Nat} {rs : System} {p : Plan} {a : Bits}
    (h : Bounded n rs) (e : buildPlan n rs=some p) :
    a∈solutionWords p ↔ a.length=n ∧ Model rs a := by
  constructor
  · intro ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    have q := plan_sound h e
    exact ⟨(p.run_length w).trans q.1,q.2 w⟩
  · rintro ⟨len,m⟩
    obtain ⟨w,wl,run⟩ := plan_covers h len m e
    exact List.mem_map.mpr ⟨w,by rw [←wl]; exact InterfaceTable.mem_words w,run⟩

end PvsNP.CNF.Affine
