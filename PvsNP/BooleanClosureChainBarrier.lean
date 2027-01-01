import PvsNP.BooleanClosureDistinctEdges

/-! Two opposing implication cycles with k internal vertices each
(k >= 2) constitute a simple binary-edge graph. They are UNSAT but
have no degree-two normalized polynomial-calculus refutation,
even when arbitrary linear combinations of derived rows are allowed. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

def sortedPair (e : Edge) : Nat × Nat :=
  (min e.1.index e.2.index,max e.1.index e.2.index)

theorem key_eq_sorted {n : Nat} {e f : Edge}
    (he : e.1.index<n ∧ e.2.index<n ∧ e.1.index≠e.2.index)
    (_hf : f.1.index<n ∧ f.2.index<n ∧ f.1.index≠f.2.index)
    (eq : edgeKey n e=edgeKey n f) : sortedPair e=sortedPair f := by
  have ea : e.1.index∈[f.1.index,f.2.index] :=
    (index_mask_mem_eq eq he.1).mp (by simp)
  have eb : e.2.index∈[f.1.index,f.2.index] :=
    (index_mask_mem_eq eq he.2.1).mp (by simp)
  simp at ea eb
  rcases ea with a|a <;> rcases eb with b|b
  · exact False.elim (he.2.2 (a.trans b.symm))
  · simp [sortedPair,a,b]
  · simp [sortedPair,a,b,Nat.min_comm,Nat.max_comm]
  · exact False.elim (he.2.2 (a.trans b.symm))

theorem sorted_nodup_simple {n : Nat} {es : List Edge}
    (valid : ∀ e∈es,e.1.index<n ∧ e.2.index<n ∧ e.1.index≠e.2.index)
    (nd : (es.map sortedPair).Nodup) : SimpleEdges n es := by
  refine ⟨valid,?_⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at nd ⊢
  apply List.Pairwise.imp_of_mem ?_ nd
  intro a b ha hb ne eq
  exact ne (key_eq_sorted (valid a ha) (valid b hb) eq)

def halfEdges (k off : Nat) (sign : Bool) : List Edge :=
  (⟨0,!sign⟩,⟨off+1,true⟩) ::
  ((List.range (k-1)).map fun i => (⟨off+i+1,false⟩,⟨off+i+2,true⟩)) ++
  [(⟨off+k,false⟩,⟨0,!sign⟩)]

def cycleEdges (k : Nat) : List Edge := halfEdges k 0 true ++ halfEdges k k false

theorem half_edges_cnf (k off : Nat) (sign : Bool) :
    edgesCNF (halfEdges k off sign)=chainHalf k off sign := by
  simp [edgesCNF,halfEdges,chainHalf,implication,opposite,List.map_map,Function.comp_def]

theorem cycle_edges_cnf (k : Nat) : edgesCNF (cycleEdges k)=chain k := by
  unfold cycleEdges chain edgesCNF
  rw [List.map_append]
  change edgesCNF (halfEdges k 0 true)++edgesCNF (halfEdges k k false)=_
  rw [half_edges_cnf,half_edges_cnf]

theorem half_edges_valid {n k off : Nat} (hk : 2≤k) (bound : off+k<n) (sign : Bool) :
    ∀ e∈halfEdges k off sign,e.1.index<n ∧ e.2.index<n ∧ e.1.index≠e.2.index := by
  intro e he
  unfold halfEdges at he
  rcases List.mem_cons.mp he with rfl|he
  · simp; omega
  · rcases List.mem_append.mp he with hm|hm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      have il := List.mem_range.mp hi
      simp
      omega
    · have eq : e=(⟨off+k,false⟩,⟨0,!sign⟩) := by simpa using hm
      subst e
      simp
      omega

def halfPairs (k off : Nat) : List (Nat × Nat) :=
  (0,off+1)::((List.range (k-1)).map fun i => (off+i+1,off+i+2))++[(0,off+k)]

theorem sorted_half_edges (k off : Nat) (sign : Bool) :
    (halfEdges k off sign).map sortedPair=halfPairs k off := by
  unfold halfEdges halfPairs sortedPair
  simp [List.map_map,Function.comp_def,Nat.min_eq_left,Nat.min_eq_right,Nat.max_eq_left,Nat.max_eq_right]

theorem half_pairs_nodup {k off : Nat} (hk : 2≤k) : (halfPairs k off).Nodup := by
  change ((0,off+1)::(((List.range (k-1)).map fun i => (off+i+1,off+i+2))++[(0,off+k)])).Nodup
  rw [List.nodup_cons,List.nodup_append]
  refine ⟨?_,?_,by simp,?_⟩
  · intro mem
    rcases List.mem_append.mp mem with hm|hm
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp hm
      have e := congrArg Prod.fst eq
      simp at e
    · have eq : (0,off+1)=(0,off+k) := by simpa using hm
      have e := congrArg Prod.snd eq
      simp at e
      omega
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp ?_ (List.nodup_range)
    intro i j ne eq
    apply ne
    have e := congrArg Prod.fst eq
    simp at e
    omega
  · intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have be : b=(0,off+k) := by simpa using hb
    rw [be] at eq
    have ee := congrArg Prod.fst eq
    simp at ee

theorem half_pairs_second {k off : Nat} (hk : 2≤k) :
    ∀ p∈halfPairs k off,off<p.2 ∧ p.2≤off+k := by
  intro p hp
  unfold halfPairs at hp
  rcases List.mem_cons.mp hp with rfl|hp
  · simp; omega
  · rcases List.mem_append.mp hp with hm|hm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      have il := List.mem_range.mp hi
      simp
      omega
    · have e : p=(0,off+k) := by simpa using hm
      subst p
      simp
      omega

theorem cycle_simple {k : Nat} (hk : 2≤k) : SimpleEdges (2*k+1) (cycleEdges k) := by
  apply sorted_nodup_simple
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact half_edges_valid hk (by omega : 0+k<2*k+1) true e h
    · exact half_edges_valid hk (by omega : k+k<2*k+1) false e h
  · unfold cycleEdges
    rw [List.map_append,sorted_half_edges,sorted_half_edges,List.nodup_append]
    refine ⟨half_pairs_nodup hk,half_pairs_nodup hk,?_⟩
    intro a ha b hb eq
    have h1 := half_pairs_second hk a ha
    have h2 := half_pairs_second hk b hb
    rw [eq] at h1
    omega

theorem chain_no_degree_two {k : Nat} (hk : 2≤k) :
    ¬ ∃ ss,Calculus.verify (2*k+1) 2 (chain k) ss=true := by
  rw [←cycle_edges_cnf]
  exact simple_edges_no_degree_two (cycle_simple hk)

theorem chain_detect_two_false {k : Nat} (hk : 2≤k) : detect (2*k+1) 2 (chain k)=false := by
  rw [←cycle_edges_cnf]
  exact simple_edges_detect_false (cycle_simple hk)

theorem chain_bounded {k : Nat} (hk : 2≤k) : BooleanPolynomial.Bounded (2*k+1) (chain k) := by
  rw [←cycle_edges_cnf]
  intro c hc l hl
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  have b := (cycle_simple hk).1 e he
  simp at hl
  rcases hl with rfl|rfl <;> first | exact b.1 | exact b.2.1

theorem implication_forward {w : Bits} {a b : Literal} (sat : clauseSat w (implication a b)=true)
    (av : litSat w a=true) : litSat w b=true := by
  rw [implication_false,av] at sat
  exact sat

theorem half_chain_forces {k off : Nat} (hk : 2≤k) (sign : Bool) (w : Bits)
    (sat : ∀ c∈chainHalf k off sign,clauseSat w c=true)
    (start : litSat w ⟨0,sign⟩=true) : litSat w ⟨0,!sign⟩=true := by
  have first : litSat w ⟨off+1,true⟩=true :=
    implication_forward (sat _ (by simp [chainHalf])) start
  have propagate (i : Nat) (hi : i<k) : litSat w ⟨off+i+1,true⟩=true := by
    induction i with
    | zero => simpa using first
    | succ i ih =>
      have il : i<k-1 := by omega
      have e : implication ⟨off+i+1,true⟩ ⟨off+i+2,true⟩∈chainHalf k off sign := by
        apply List.mem_cons.mpr
        exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr il,rfl⟩))
      have prev := ih (by omega)
      have next := implication_forward (sat _ e) prev
      simpa [Nat.add_assoc] using next
  have last : litSat w ⟨off+k,true⟩=true := by
    have q := propagate (k-1) (by omega)
    have e : off+(k-1)+1=off+k := by omega
    simpa only [e] using q
  exact implication_forward (sat _ (by simp [chainHalf])) last

theorem chain_unsatisfiable {k : Nat} (hk : 2≤k) : ¬ Satisfiable (chain k) := by
  intro sat
  obtain ⟨w,_,yes⟩ := (bounded_sat (chain_bounded hk)).mp sat
  have all := List.all_eq_true.mp yes
  cases v : value w 0
  · have s : litSat w ⟨0,false⟩=true := by simp [litSat,value] at v ⊢; simp [v]
    have r := half_chain_forces hk false w (fun c hc => all c (List.mem_append_right _ hc)) s
    simp [litSat,value] at v r
    simp [v] at r
  · have s : litSat w ⟨0,true⟩=true := by simpa [litSat,value] using v
    have r := half_chain_forces hk true w (fun c hc => all c (List.mem_append_left _ hc)) s
    simp [litSat,value] at v r
    simp [v] at r

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
