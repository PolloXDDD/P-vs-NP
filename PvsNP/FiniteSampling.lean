import Lean

/-! Finite uniform sample spaces, counted as lists of outcomes.
Multiplicity is intentional: repeated outcomes count separate
draws, and all union-bound inequalities remain valid. -/
set_option autoImplicit false
namespace PvsNP.FiniteSampling

def tuples {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun x => (tuples alphabet k).map (x::·)

theorem sum_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum=xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem tuple_length {α : Type} (xs : List α) (k : Nat) :
    (tuples xs k).length=xs.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [tuples,List.length_flatMap,ih,sum_const,Nat.pow_succ,Nat.mul_comm]

theorem tuple_mem {α : Type} {xs : List α} {k : Nat} {w : List α} :
    w∈tuples xs k ↔ w.length=k ∧ ∀ x∈w,x∈xs := by
  induction k generalizing w with
  | zero =>
    simp only [tuples,List.mem_singleton,List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact And.left
  | succ k ih =>
    cases w with
    | nil => simp [tuples]
    | cons x w =>
      simp only [tuples,List.mem_flatMap,List.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨a,ha,v,hv,rfl,rfl⟩
        obtain ⟨l,mem⟩ := ih.mp hv
        exact ⟨by simp [l],fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ ha) (mem y)⟩
      · rintro ⟨l,mem⟩
        refine ⟨x,mem x (by simp),w,ih.mpr ⟨by simpa using l,fun y hy => mem y (by simp [hy])⟩,rfl,rfl⟩

theorem filter_or_le {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter fun x => p x || q x).length≤(xs.filter p).length+(xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases a : p x <;> cases b : q x <;> simp [a,b] at * <;> omega

theorem filter_any_le {α β : Type} (xs : List α) (ys : List β) (p : β → α → Bool) :
    (xs.filter fun x => ys.any fun y => p y x).length≤
      (ys.map fun y => (xs.filter (p y)).length).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have e := filter_or_le xs (p y) (fun x => ys.any fun z => p z x)
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    omega

theorem filter_not_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length+(xs.filter fun x => !p x).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases b : p x <;> simp [b] at * <;> omega

theorem filter_all_product {α : Type} (xs : List α) (ws : List (List α)) (p : α → Bool) :
    (xs.flatMap fun x => ws.map (x::·)).filter (fun w => w.all p)=
      (xs.filter p).flatMap fun x => (ws.filter (fun w => w.all p)).map (x::·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
    cases e : p x
    · simp [List.filter_map,Function.comp_def,e]
    · simp [List.filter_map,Function.comp_def,e]

theorem filter_all_tuples {α : Type} (xs : List α) (k : Nat) (p : α → Bool) :
    (tuples xs k).filter (fun w => w.all p)=tuples (xs.filter p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tuples,filter_all_product,ih,tuples]

theorem count_all_tuples {α : Type} (xs : List α) (k : Nat) (p : α → Bool) :
    ((tuples xs k).filter fun w => w.all p).length=(xs.filter p).length^k := by
  rw [filter_all_tuples,tuple_length]

theorem filter_len_mono {α : Type} (xs : List α) {p q : α → Bool}
    (inc : ∀ x∈xs,p x=true → q x=true) : (xs.filter p).length≤(xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => inc y (by simp [hy]))
    cases a : p x
    · cases b : q x <;> simp [a,b] <;> omega
    · have b := inc x (by simp) a
      simp [a,b]
      omega

theorem sum_le_sum {α : Type} (xs : List α) (p q : α → Nat)
    (le : ∀ x∈xs,p x≤q x) : (xs.map p).sum≤(xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := le x (by simp)
    have b := ih (fun y hy => le y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem sum_add {α : Type} (xs : List α) (p q : α → Nat) :
    (xs.map fun x => p x+q x).sum=(xs.map p).sum+(xs.map q).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,Nat.add_assoc,Nat.add_left_comm]

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum=
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [sum_const]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [sum_add,ih]

def indicator (b : Bool) : Nat := if b then 1 else 0

theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun x => indicator (p x)).sum=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases e : p x <;> simp [indicator,e,Nat.add_comm]

theorem indicator_le {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length≤xs.length := List.length_filter_le _ _

def trueCount : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+trueCount bs

def selectedAll {α : Type} (p : α → Bool) : List Bool → List α → Bool
  | [],[] => true
  | b::bs,x::xs => (!b || p x) && selectedAll p bs xs
  | _,_ => false

theorem filter_selected_product {α : Type} (xs : List α) (ws : List (List α))
    (p : α → Bool) (b : Bool) (bs : List Bool) :
    (xs.flatMap fun x => ws.map (x::·)).filter (selectedAll p (b::bs))=
      (xs.filter fun x => !b || p x).flatMap
        fun x => (ws.filter (selectedAll p bs)).map (x::·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
    cases e : (!b || p x)
    · simp [List.filter_map,Function.comp_def,selectedAll,e]
    · simp [List.filter_map,Function.comp_def,selectedAll,e]

theorem count_selected_tuples {α : Type} (xs : List α) (p : α → Bool) (bs : List Bool) :
    ((tuples xs bs.length).filter (selectedAll p bs)).length=
      (xs.filter p).length^(trueCount bs)*xs.length^(bs.length-trueCount bs) := by
  have le (s : List Bool) : trueCount s≤s.length := by
    induction s with
    | nil => simp [trueCount]
    | cons b s ih => cases b <;> simp [trueCount] <;> omega
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,tuples,filter_selected_product,List.length_flatMap]
    simp only [List.length_map,sum_const,ih]
    have bl := le bs
    cases b
    · simp only [Bool.not_false,Bool.true_or,trueCount,Bool.false_eq_true,ite_false,
        Nat.zero_add]
      rw [show bs.length+1-trueCount bs=(bs.length-trueCount bs)+1 by omega,Nat.pow_succ]
      try rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
      ac_rfl
    · simp only [Bool.not_true,Bool.false_or,trueCount,ite_true]
      rw [show bs.length+1-(1+trueCount bs)=bs.length-trueCount bs by omega,
        show 1+trueCount bs=trueCount bs+1 by omega,Nat.pow_succ]
      try rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
      ac_rfl

theorem selected_all_at {α : Type} {p : α → Bool} {bs : List Bool} {xs : List α}
    (h : selectedAll p bs xs=true) {i : Nat} (bit : bs[i]?=some true)
    {x : α} (ref : xs[i]?=some x) : p x=true := by
  induction bs generalizing xs i with
  | nil => simp at bit
  | cons b bs ih =>
    cases xs with
    | nil => simp at ref
    | cons a xs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero =>
        have e : b=true := by simpa using bit
        have q : a=x := by simpa using ref
        simpa [e,q] using head
      | succ i => exact ih tail bit ref

theorem selected_all_of_at {α : Type} {p : α → Bool} {bs : List Bool} {xs : List α}
    (len : bs.length=xs.length)
    (h : ∀ (i : Nat) (x : α),bs[i]?=some true → xs[i]?=some x → p x=true) :
    selectedAll p bs xs=true := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons a xs => simp at len
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons a xs =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,ih (by simpa using len) (fun i x bi xi => h (i+1) x bi xi)⟩
      cases b
      · rfl
      · simpa using h 0 a rfl rfl

end PvsNP.FiniteSampling
