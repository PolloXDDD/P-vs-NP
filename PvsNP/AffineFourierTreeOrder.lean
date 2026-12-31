import PvsNP.AffineFourierTreeBounds

/-! Tree choice is separated from correctness. A balanced adjacent
builder preserves leaf order. A rank-aware greedy builder may
reorder, but its leaf permutation is verified for every fuel. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def forestFlatten (xs : List ClauseTree) : FormCNF := xs.flatMap ClauseTree.flatten

def forestTree : List ClauseTree → ClauseTree
  | [] => .empty
  | t::ts => .node t (forestTree ts)

theorem forest_tree_flatten (xs : List ClauseTree) :
    (forestTree xs).flatten=forestFlatten xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    change t.flatten++(forestTree ts).flatten=_
    rw [ih]
    rfl

def packPairs : List ClauseTree → List ClauseTree
  | l::r::ts => .node l r::packPairs ts
  | ts => ts

theorem pack_flatten (xs : List ClauseTree) :
    forestFlatten (packPairs xs)=forestFlatten xs := by
  induction xs using packPairs.induct with
  | case1 l r ts ih =>
    change (l.flatten++r.flatten)++forestFlatten (packPairs ts)=_
    rw [ih,List.append_assoc]
    rfl
  | case2 ts h => cases ts with
    | nil => rfl
    | cons t ts =>
      cases ts with
      | nil => rfl
      | cons r rs => exact False.elim (h t r rs rfl)

def balancedForest : Nat → List ClauseTree → ClauseTree
  | 0,xs => forestTree xs
  | _+1,[] => .empty
  | _+1,[t] => t
  | k+1,l::r::ts => balancedForest k (packPairs (l::r::ts))

theorem balanced_flatten (fuel : Nat) (xs : List ClauseTree) :
    (balancedForest fuel xs).flatten=forestFlatten xs := by
  induction fuel generalizing xs with
  | zero => exact forest_tree_flatten xs
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons l xs =>
      cases xs with
      | nil => simp [balancedForest,forestFlatten]
      | cons r ts =>
        rw [balancedForest,ih,pack_flatten]

def balancedTree (f : FormCNF) : ClauseTree :=
  balancedForest f.length (f.map ClauseTree.leaf)

theorem leaf_forest (f : FormCNF) : forestFlatten (f.map ClauseTree.leaf)=f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change c::forestFlatten (f.map ClauseTree.leaf)=_
    rw [ih]

theorem balanced_tree_exact (f : FormCNF) : (balancedTree f).flatten=f := by
  rw [balancedTree,balanced_flatten,leaf_forest]

/-- Enumerate a selected indexed position and its unselected rest.
Equal-valued positions remain separate. -/
def choices {α : Type} : List α → List (α × List α)
  | [] => []
  | x::xs => (x,xs)::(choices xs).map (fun z => (z.1,x::z.2))

theorem choice_perm {α : Type} {xs : List α} {x : α} {rest : List α}
    (h : (x,rest)∈choices xs) : xs.Perm (x::rest) := by
  induction xs generalizing x rest with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact List.Perm.refl _
    · obtain ⟨⟨y,ys⟩,hy,e⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ((ih hy).cons a).trans (List.Perm.swap y a ys)

theorem choices_length {α : Type} (xs : List α) : (choices xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [choices,ih]

theorem choice_length {α : Type} {xs : List α} {x : α} {rest : List α}
    (h : (x,rest)∈choices xs) : rest.length+1=xs.length :=
  (choice_perm h).length_eq.symm

def pairChoices (xs : List ClauseTree) : List (ClauseTree × List ClauseTree) :=
  (choices xs).flatMap fun (l,rest) =>
    (choices rest).map fun (r,tail) => (ClauseTree.node l r,tail)

theorem forest_perm {xs ys : List ClauseTree} (h : xs.Perm ys) :
    (forestFlatten xs).Perm (forestFlatten ys) := by
  exact (h.map ClauseTree.flatten).flatten

theorem pair_choice_info {xs : List ClauseTree} {t : ClauseTree} {rest : List ClauseTree}
    (h : (t,rest)∈pairChoices xs) :
    (forestFlatten xs).Perm (forestFlatten (t::rest)) ∧ rest.length+2=xs.length := by
  obtain ⟨⟨l,ls⟩,hl,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨r,rs⟩,hr,e⟩ := List.mem_map.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have hp := (choice_perm hl).trans ((choice_perm hr).cons l)
  have hx := forest_perm hp
  refine ⟨?_,?_⟩
  · change (forestFlatten xs).Perm ((l.flatten++r.flatten)++forestFlatten rs)
    rw [List.append_assoc]
    exact hx
  · have len := hp.length_eq
    simp only [List.length_cons] at len
    omega

def score (n : Nat) (z : ClauseTree × List ClauseTree) : Nat :=
  treeRank n z.1 (forestFlatten z.2)

def bestChoice (n : Nat) : List (ClauseTree × List ClauseTree) → Option (ClauseTree × List ClauseTree)
  | [] => none
  | z::zs =>
    match bestChoice n zs with
    | none => some z
    | some w => if score n z≤score n w then some z else some w

theorem best_mem {n : Nat} {xs : List (ClauseTree × List ClauseTree)}
    {z : ClauseTree × List ClauseTree} (h : bestChoice n xs=some z) : z∈xs := by
  induction xs with
  | nil => contradiction
  | cons w ws ih =>
    unfold bestChoice at h
    cases e : bestChoice n ws with
    | none =>
      simp only [e,Option.some.injEq] at h
      subst z
      exact List.mem_cons_self
    | some u =>
      rw [e] at h
      change (if score n w≤score n u then some w else some u)=some z at h
      split at h
      · cases h
        exact List.mem_cons_self
      · cases h
        exact List.mem_cons_of_mem _ (ih e)

theorem best_min {n : Nat} {xs : List (ClauseTree × List ClauseTree)}
    {z : ClauseTree × List ClauseTree} (h : bestChoice n xs=some z) :
    ∀ w∈xs,score n z≤score n w := by
  induction xs generalizing z with
  | nil => contradiction
  | cons v vs ih =>
    unfold bestChoice at h
    cases e : bestChoice n vs with
    | none =>
      have no : vs=[] := by
        cases vs with
        | nil => rfl
        | cons a as =>
          unfold bestChoice at e
          cases ea : bestChoice n as with
          | none => rw [ea] at e; contradiction
          | some b =>
            rw [ea] at e
            change (if score n a≤score n b then some a else some b)=none at e
            split at e <;> contradiction
      have eq : v=z := by simpa only [e,Option.some.injEq] using h
      subst vs
      subst z
      intro w hw
      have e : w=v := by simpa using hw
      subst w
      exact Nat.le_refl _
    | some u =>
      rw [e] at h
      change (if score n v≤score n u then some v else some u)=some z at h
      split at h
      next yes =>
        cases h
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact Nat.le_refl _
        · exact Nat.le_trans yes (ih e _ hm)
      next no =>
        cases h
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · omega
        · exact ih e _ hm

def greedyForest (n : Nat) : Nat → List ClauseTree → ClauseTree
  | 0,xs => forestTree xs
  | _+1,[] => .empty
  | _+1,[t] => t
  | fuel+1,l::r::ts =>
    match bestChoice n (pairChoices (l::r::ts)) with
    | none => forestTree (l::r::ts)
    | some (p,rest) => greedyForest n fuel (p::rest)

theorem greedy_perm (n fuel : Nat) (xs : List ClauseTree) :
    (forestFlatten xs).Perm (greedyForest n fuel xs).flatten := by
  induction fuel generalizing xs with
  | zero => rw [greedyForest,forest_tree_flatten]
  | succ fuel ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons l xs =>
      cases xs with
      | nil => simp [greedyForest,forestFlatten]
      | cons r ts =>
        unfold greedyForest
        cases e : bestChoice n (pairChoices (l::r::ts)) with
        | none => rw [forest_tree_flatten]
        | some z =>
          obtain ⟨p,rest⟩ := z
          exact (pair_choice_info (best_mem e)).1.trans (ih _)

def greedyTree (n : Nat) (f : FormCNF) : ClauseTree :=
  greedyForest n f.length (f.map ClauseTree.leaf)

theorem greedy_tree_perm (n : Nat) (f : FormCNF) : f.Perm (greedyTree n f).flatten := by
  have h := greedy_perm n f.length (f.map ClauseTree.leaf)
  rwa [leaf_forest] at h

theorem greedy_count_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    treeCount n (greedyTree n f)=Int.ofNat (countForms n [] f) :=
  tree_count_perm hf (greedy_tree_perm n f)

theorem balanced_count_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    treeCount n (balancedTree f)=Int.ofNat (countForms n [] f) :=
  tree_count_perm hf (by rw [balanced_tree_exact])

end PvsNP.CNF.Affine.Fourier
