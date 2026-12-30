import PvsNP.EqualityDiagram

/-! A cut lower bound for any variable ordering of a matching of
Boolean equalities. It depends on the number of independent pairs
split by the cut, not on the number of variables on either side. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram
open ParityProjection (words words_length words_nodup word_length)
open Residual (satisfies)

theorem encode_decode {s : List Nat} {w : Bits}
    (nd : s.Nodup) (len : w.length=s.length) :
    s.map (InterfaceTable.decode s w)=w := by
  induction s generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons b bs => simp at len
  | cons i is ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      have nd' := List.nodup_cons.mp nd
      have l : bs.length=is.length := by simpa using len
      simp only [List.map_cons,InterfaceTable.decode,ite_true,List.cons.injEq,true_and]
      have eq : is.map (fun j => if j=i then b else InterfaceTable.decode is bs j)=
          is.map (InterfaceTable.decode is bs) := by
        apply List.map_congr_left
        intro j hj
        have ne : j≠i := fun e => nd'.1 (e ▸ hj)
        simp [ne]
      rw [eq,ih nd'.2 l]

def matching (n : Nat) : Formula :=
  (List.range n).flatMap fun i => LocalObstruction.eqPair i (n+i)

theorem matching_exact (n : Nat) (a : Nat → Bool) :
    satisfies a (matching n) ↔ ∀ i<n, a i=a (n+i) := by
  constructor
  · intro h i hi
    apply (LocalObstruction.eqPair_correct a i (n+i)).mp
    intro c hc
    exact h c (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hc⟩)
  · intro h c hc
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hc
    exact (LocalObstruction.eqPair_correct a i (n+i)).mpr
      (h i (List.mem_range.mp hi)) c hm

def pairedAssignment (n : Nat) (ids : List Nat) (w : Bits) (i : Nat) : Bool :=
  InterfaceTable.decode ids w (if i<n then i else i-n)

theorem paired_assignment_matches (n : Nat) (ids : List Nat) (w : Bits) :
    satisfies (pairedAssignment n ids w) (matching n) := by
  apply (matching_exact n _).mpr
  intro i hi
  have ne : ¬ n+i<n := by omega
  simp [pairedAssignment,hi,ne]

def Crosses (n : Nat) (pre post : List Nat) (i : Nat) : Prop :=
  (i∈pre ∧ n+i∈post) ∨ (n+i∈pre ∧ i∈post)

def mixed (pre : List Nat) (a b : Nat → Bool) (i : Nat) : Bool :=
  if i∈pre then a i else b i

theorem mixed_pre (pre : List Nat) (a b : Nat → Bool) :
    pre.map (mixed pre a b)=pre.map a := by
  apply List.map_congr_left
  intro i hi
  simp [mixed,hi]

theorem mixed_post {pre post : List Nat}
    (disj : ∀ i∈post, i∉pre) (a b : Nat → Bool) :
    post.map (mixed pre a b)=post.map b := by
  apply List.map_congr_left
  intro i hi
  simp [mixed,disj i hi]

theorem mixed_cross_equal {n : Nat} {pre post ids : List Nat}
    (disj : ∀ i∈post, i∉pre)
    {u v : Bits} {i : Nat} (hi : i<n) (cross : Crosses n pre post i)
    (sat : satisfies (mixed pre (pairedAssignment n ids u)
      (pairedAssignment n ids v)) (matching n)) :
    InterfaceTable.decode ids u i=InterfaceTable.decode ids v i := by
  have eq := (matching_exact n _).mp sat i hi
  have no : ¬ n+i<n := by omega
  rcases cross with ⟨hp,hs⟩ | ⟨hp,hs⟩
  · simpa [mixed,pairedAssignment,hp,disj _ hs,hi,no] using eq
  · have e : InterfaceTable.decode ids v i=InterfaceTable.decode ids u i := by
      simpa [mixed,pairedAssignment,hp,disj _ hs,hi,no] using eq
    exact e.symm

def RepresentsMatching {w : Nat} (d : Diagram w) (n : Nat)
    (pre post : List Nat) : Prop :=
  ∀ a : Nat → Bool, eval d ((pre.map a)++(post.map a))=true ↔
    satisfies a (matching n)

theorem crossing_state_injective {w n : Nat} {d : Diagram w}
    {pre post ids : List Nat}
    (nd : ids.Nodup) (lt : ∀ i∈ids, i<n)
    (cross : ∀ i∈ids, Crosses n pre post i)
    (disj : ∀ i∈post, i∉pre)
    (correct : RepresentsMatching d n pre post)
    {u v : Bits} (hu : u.length=ids.length) (hv : v.length=ids.length)
    (eq : residualState d (pre.map (pairedAssignment n ids u))=
      residualState d (pre.map (pairedAssignment n ids v))) :
    u=v := by
  let a := pairedAssignment n ids u
  let b := pairedAssignment n ids v
  have same := same_state_same_suffix d (a := pre.map a) (b := pre.map b)
    (by simp) eq (post.map b)
  have sat := (correct b).mpr (paired_assignment_matches n ids v)
  have mixSat : satisfies (mixed pre a b) (matching n) := by
    apply (correct _).mp
    rw [mixed_pre,mixed_post disj,same]
    exact sat
  have values : ids.map (InterfaceTable.decode ids u)=ids.map (InterfaceTable.decode ids v) := by
    apply List.map_congr_left
    intro i hi
    exact mixed_cross_equal disj (lt i hi) (cross i hi) mixSat
  rw [encode_decode nd hu,encode_decode nd hv] at values
  exact values

/-- On any cut of any read-once ordering, each crossed matching edge
    may carry one independent bit. All 2^k choices are distinguishable
    by an appropriate suffix, even though the CNF has only 2n clauses. -/
theorem matching_cut_width {w n : Nat} (d : Diagram w)
    (pre post ids : List Nat)
    (nd : ids.Nodup) (lt : ∀ i∈ids, i<n)
    (cross : ∀ i∈ids, Crosses n pre post i)
    (disj : ∀ i∈post, i∉pre)
    (correct : RepresentsMatching d n pre post) :
    2^ids.length≤w := by
  let states := fun u => residualState d (pre.map (pairedAssignment n ids u))
  have unique : ((words ids.length).map states).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (R := fun a b : Bits => a≠b) _ (words_nodup _)
    intro u v hu hv ne eq
    exact ne (crossing_state_injective nd lt cross disj correct
      (word_length hu) (word_length hv) eq)
  have bound := List.Nodup.length_le_of_subset unique
    (l₂ := List.finRange w) (fun s _ => List.mem_finRange s)
  simpa [words_length] using bound

theorem matching_count (n : Nat) : (matching n).length=2*n := by
  have h (is : List Nat) :
      (is.flatMap fun i => LocalObstruction.eqPair i (n+i)).length=2*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp [LocalObstruction.eqPair] at ih ⊢
      omega
  simpa [matching] using h (List.range n)

end PvsNP.CNF.DecisionDiagram

namespace PvsNP.CNF.DecisionDiagram

/-- The simple block ordering reads every first endpoint before
    any second endpoint. Its width is exponential in the number
    of pairs, even though there are only two clauses per pair. -/
theorem matching_block_width {w : Nat} (d : Diagram w) (n : Nat)
    (correct : RepresentsMatching d n (List.range n) (List.range' n n)) :
    2^n≤w := by
  have h := matching_cut_width d (List.range n) (List.range' n n) (List.range n)
    List.nodup_range (fun i hi => List.mem_range.mp hi)
    (fun i hi => .inl ⟨hi,by have lt := List.mem_range.mp hi; simp [List.mem_range']; omega⟩)
    (fun i hi hn => by
      have a := List.mem_range.mp hn
      simp [List.mem_range'] at hi
      omega)
    correct
  simpa using h

end PvsNP.CNF.DecisionDiagram
