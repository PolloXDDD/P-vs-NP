import PvsNP.BooleanWide
import PvsNP.SignedGroupBounds

/-! A finite integer-grid identity test for multilinear extensions.
This bounds false negatives of a uniform grid sample; it does not
assume that evaluating the extension takes polynomial time. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial

def grid : Nat → Nat → List (List Int)
  | 0,_ => [[]]
  | n+1,m => (grid n m).flatMap fun xs =>
      (List.range m).map fun i => (Int.ofNat i)::xs

theorem grid_length (n m : Nat) : (grid n m).length=m^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [grid,List.length_flatMap,DecisionDiagram.Branching.CoverTable.Signed.sum_const,
      ih,Nat.pow_succ]

theorem grid_point_length {n m : Nat} {xs : List Int} (h : xs∈grid n m) :
    xs.length=n := by
  induction n generalizing xs with
  | zero => simpa [grid] using h
  | succ n ih =>
    obtain ⟨ys,hy,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    simp [ih hy]

def roots (m : Nat) (a b : Int) : List Nat :=
  (List.range m).filter fun i => a+Int.ofNat i*b==0

theorem roots_length (m : Nat) (a b : Int) : (roots m a b).length≤m := by
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem roots_one {m : Nat} {a b : Int} (h : b≠0) :
    (roots m a b).length≤1 := by
  cases e : roots m a b with
  | nil => simp
  | cons x xs =>
    have nd : (roots m a b).Nodup := List.Pairwise.filter _ List.nodup_range
    have hx : x∈roots m a b := by simp [e]
    have ex : a+Int.ofNat x*b=0 := by simpa [roots] using (List.mem_filter.mp hx).2
    have sub : roots m a b ⊆ [x] := by
      intro y hy
      have ey : a+Int.ofNat y*b=0 := by simpa [roots] using (List.mem_filter.mp hy).2
      have eq : (Int.ofNat y-Int.ofNat x)*b=0 := by rw [Int.sub_mul]; omega
      have z : Int.ofNat y-Int.ofNat x=0 := (Int.mul_eq_zero.mp eq).resolve_right h
      have xy : y=x := Int.ofNat.inj (Int.sub_eq_zero.mp z)
      simp [xy]
    simpa [e] using nd.length_le_of_subset sub

def zeroCount (n m : Nat) (f : Bits → Int) : Nat :=
  ((grid n m).filter fun xs => interpolate xs f==0).length

theorem affine_extension (x : Int) (xs : List Int) (f : Bits → Int) :
    interpolate (x::xs) f=interpolate xs (fun w => f (false::w))+
      x*interpolate xs (fun w => f (true::w)-f (false::w)) := by
  rw [interpolate,interpolate_sub,Int.sub_mul,Int.one_mul,Int.mul_sub]
  omega

theorem zeroCount_step (n m : Nat) (f : Bits → Int) :
    zeroCount (n+1) m f=((grid n m).map fun xs =>
      (roots m (interpolate xs (fun w => f (false::w)))
        (interpolate xs (fun w => f (true::w)-f (false::w)))).length).sum := by
  simp [zeroCount,grid,List.filter_flatMap,List.length_flatMap,List.filter_map,
    Function.comp_def,affine_extension,roots]

theorem sum_pointwise_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_zero_flags {α : Type} (xs : List α) (p : α → Bool) (m : Nat) :
    (xs.map (fun x => 1+if p x then m else 0)).sum=xs.length+m*(xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases e : p x <;> simp [e,ih,Nat.mul_succ] <;> omega

theorem sum_zero_only {α : Type} (xs : List α) (p : α → Bool) (m : Nat) :
    (xs.map (fun x => if p x then m else 0)).sum=m*(xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases e : p x <;> simp [e,ih,Nat.mul_succ] <;> omega

/-- Scaled Schwartz-Zippel for a Boolean multilinear extension:
for any nonzero Boolean function on n inputs, the number Z of
zero values on the m-point integer grid obeys m*Z ≤ n*m^n. -/
theorem zero_grid_bound (n m : Nat) (f : Bits → Int)
    (nonzero : ∃ w : Bits,w.length=n ∧ f w≠0) :
    m*zeroCount n m f≤n*m^n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨w,l,h⟩ := nonzero
    have e : w=[] := List.length_eq_zero_iff.mp l
    subst w
    have e : ([[]].filter (fun xs : List Int => interpolate xs f==0))=[] := by
      simp [interpolate,h]
    change m*([[]].filter (fun xs : List Int => interpolate xs f==0)).length≤0
    rw [e]
    simp
  | succ n ih =>
    let lo := fun w : Bits => f (false::w)
    let delta := fun w : Bits => f (true::w)-f (false::w)
    rw [zeroCount_step]
    change m*((grid n m).map (fun xs => (roots m (interpolate xs lo)
      (interpolate xs delta)).length)).sum≤_
    by_cases d : ∃ w : Bits,w.length=n ∧ delta w≠0
    · have bound := ih delta d
      have le := sum_pointwise_le (grid n m)
        (fun xs => (roots m (interpolate xs lo) (interpolate xs delta)).length)
        (fun xs => 1+if interpolate xs delta==0 then m else 0) (by
          intro xs _
          by_cases z : interpolate xs delta=0
          · have b := roots_length m (interpolate xs lo) (interpolate xs delta)
            simp [z] at b ⊢
            omega
          · simpa [z] using roots_one z)
      rw [sum_zero_flags,grid_length] at le
      change _≤m^n+m*zeroCount n m delta at le
      calc
        _≤m*(m^n+m*zeroCount n m delta) := Nat.mul_le_mul_left _ le
        _≤m*(m^n+n*m^n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
        _=(n+1)*m^(n+1) := by rw [Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.one_mul]; simp [Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]
    · have zero (w : Bits) (l : w.length=n) : delta w=0 :=
        Classical.byContradiction fun h => d ⟨w,l,h⟩
      have lnonzero : ∃ w : Bits,w.length=n ∧ lo w≠0 := by
        obtain ⟨w,l,nz⟩ := nonzero
        cases w with
        | nil => simp at l
        | cons b ws =>
          have len : ws.length=n := by simpa using l
          refine ⟨ws,len,?_⟩
          cases b
          · exact nz
          · have eq := zero ws len
            unfold delta at eq
            unfold lo
            omega
      have bound := ih lo lnonzero
      have le := sum_pointwise_le (grid n m)
        (fun xs => (roots m (interpolate xs lo) (interpolate xs delta)).length)
        (fun xs => if interpolate xs lo==0 then m else 0) (by
          intro xs hx
          have dz : interpolate xs delta=0 := by
            rw [interpolate_congr xs (fun w l => zero w (l.trans (grid_point_length hx))),interpolate_zero]
          rw [dz]
          by_cases z : interpolate xs lo=0
          · simpa [z] using roots_length m (interpolate xs lo) 0
          · simp [roots,z])
      rw [sum_zero_only] at le
      change _≤m*zeroCount n m lo at le
      calc
        _≤m*(m*zeroCount n m lo) := Nat.mul_le_mul_left _ le
        _≤m*(n*m^n) := Nat.mul_le_mul_left _ bound
        _=n*m^(n+1) := by rw [Nat.pow_succ]; ac_rfl
        _≤(n+1)*m^(n+1) := Nat.mul_le_mul_right _ (by omega)

end PvsNP.CNF.BooleanPolynomial

namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable (compile)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def weightedZeroCount (n m : Nat) (f : Formula) : Nat :=
  ((grid n m).filter fun xs =>
    weightedSigned f.length (compile f (List.range n)) xs==0).length

theorem weighted_zero_count_eq {n m : Nat} {f : Formula} (h : Bounded n f) :
    weightedZeroCount n m f=zeroCount n m (fun w => indicator (formulaSat w f)) := by
  unfold weightedZeroCount zeroCount
  congr 1
  apply List.filter_congr
  intro xs hx
  have l := grid_point_length hx
  rw [←l,weighted_cnf_extension xs f (l.symm ▸ h),cnf_extension xs f (l.symm ▸ h)]

theorem weighted_grid_bound {n m : Nat} {f : Formula}
    (h : Bounded n f) (sat : Satisfiable f) :
    m*weightedZeroCount n m f≤n*m^n := by
  rw [weighted_zero_count_eq h]
  obtain ⟨w,l,yes⟩ := (bounded_sat h).mp sat
  apply zero_grid_bound
  exact ⟨w,l,by simp [indicator,yes]⟩

theorem weighted_grid_unsat {n m : Nat} {f : Formula} (h : Bounded n f)
    (no : ¬ Satisfiable f) : weightedZeroCount n m f=m^n := by
  unfold weightedZeroCount
  have e : ((grid n m).filter fun xs =>
      weightedSigned f.length (compile f (List.range n)) xs==0)=grid n m := by
    apply List.filter_eq_self.mpr
    intro xs hx
    have l := grid_point_length hx
    rw [←l,weighted_unsat_zero no xs (l.symm ▸ h)]
    rfl
  rw [e,grid_length]

theorem weighted_grid_hitting {n : Nat} {f : Formula} (h : Bounded n f) :
    Satisfiable f ↔ ∃ xs∈grid n (n+1),
      weightedSigned f.length (compile f (List.range n)) xs≠0 := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    have all : weightedZeroCount n (n+1) f=(n+1)^n := by
      unfold weightedZeroCount
      rw [List.filter_eq_self.mpr (fun xs hx => by
        have eq : weightedSigned f.length (compile f (List.range n)) xs=0 :=
          Classical.byContradiction fun nz => no ⟨xs,hx,nz⟩
        simp [eq]),grid_length]
    have b := weighted_grid_bound (m := n+1) h yes
    rw [all,Nat.add_mul,Nat.one_mul] at b
    have pos : 0<(n+1)^n := Nat.pow_pos (by omega)
    omega
  · rintro ⟨xs,hx,ne⟩
    apply Classical.byContradiction
    intro no
    have l := grid_point_length hx
    apply ne
    rw [←l,weighted_unsat_zero no xs (l.symm ▸ h)]

end PvsNP.CNF.BooleanPolynomial
