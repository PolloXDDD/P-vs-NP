import PvsNP.BooleanPCExpansionBarrier

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (nodup_map_inj)
open Triangular (Vector Below Pivot Reduced zero add)

def twoClauses : Formula := [[⟨0,true⟩,⟨1,true⟩],[⟨2,false⟩,⟨3,true⟩]]

theorem two_bound : BooleanPolynomial.Bounded 4 twoClauses := by
  intro c hc l hl
  simp [twoClauses] at hc
  rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> decide

theorem two_occurs {j x : Nat} (h : j<2) :
    Occurs twoClauses j x ↔ x=2*j ∨ x=2*j+1 := by
  have jj : j=0 ∨ j=1 := by omega
  rcases jj with rfl|rfl <;> simp [Occurs,clauseAt,twoClauses,eq_comm]

theorem two_expansion : BoundaryExpansion 4 twoClauses 3 2 1 := by
  intro s small
  let xs := s.map (fun j => 2*j) ++ s.map (fun j => 2*j+1)
  have nd : xs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_inj small.1 _ (by omega),nodup_map_inj small.1 _ (by omega),?_⟩
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    omega
  have sub : xs⊆boundaryList 4 twoClauses s := by
    intro x hx
    have claim (j : Nat) (hj : j∈s) (e : x=2*j ∨ x=2*j+1) :
        x∈boundaryList 4 twoClauses s := by
      have jl := small.2.1 j hj
      change j<2 at jl
      refine mem_boundary.mpr ⟨by omega,⟨j,hj,(two_occurs jl).mpr e,?_⟩⟩
      intro k hk occ
      have kl := small.2.1 k hk
      change k<2 at kl
      have z := (two_occurs kl).mp occ
      omega
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact claim j hj (Or.inl rfl)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact claim j hj (Or.inr rfl)
  have len := nd.length_le_of_subset sub
  simp [xs] at len
  omega

-- Width two inputs are admitted, and the spare third layer is usable.
noncomputable def twoPlan : SupportPlan 4 3 3 twoClauses :=
  makeSupportPlan two_expansion (by decide) (by decide)

example : globalReduce twoPlan (clauseFalse 4 (clauseAt twoClauses 0))=zero :=
  global_axiom twoPlan two_bound two_expansion (by decide) (by decide) (by decide) (by decide) (by decide)

example : globalReduce twoPlan (timesVar 4 2 (clauseFalse 4 (clauseAt twoClauses 0)))=zero :=
  global_variable_zero twoPlan two_bound two_expansion (by decide) (by decide) (by decide)
    (by decide : 2+1≤3) (by decide : degreeOK 4 2 (clauseFalse 4 (clauseAt twoClauses 0))=true)
    (global_axiom twoPlan two_bound two_expansion (by decide) (by decide) (by decide) (by decide) (by decide))

example (ss : List Step) : Calculus.verify 4 2 twoClauses ss=false :=
  expansion_no_refutation two_expansion (by decide) (by decide) (by decide) ss

example : detect 4 2 twoClauses=false :=
  expansion_detect_false two_expansion (by decide) (by decide) (by decide)

-- Noncomputable normal form checked against a concrete two-coordinate
-- subspace: the relation x₁+x₀ is zero, so x₁ reduces to x₀.
def bitVector (i : Nat) : Vector := fun j => j==i

def paired : Vector := add (bitVector 0) (bitVector 1)

def pairedSpace : Triangular.Space where
  mem p := p=zero ∨ p=paired
  zero_mem := Or.inl rfl
  add_mem := by
    intro p q hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact Or.inl (Triangular.add_zero _)
    · exact Or.inr (by rw [Triangular.add_comm,Triangular.add_zero])
    · exact Or.inr (Triangular.add_zero _)
    · exact Or.inl (Triangular.add_self _)

theorem bit_below {i k : Nat} (h : i<k) : Below k (bitVector i) := by
  intro j hj
  simp [bitVector,show j≠i by omega]

theorem bit0_reduced : Reduced pairedSpace (bitVector 0) := by
  intro i hi
  by_cases eq : i=0
  · subst i
    obtain ⟨v,hv,h0,h1⟩ := hi
    rcases hv with rfl|rfl
    · contradiction
    · have e := h1 1 (by decide)
      contradiction
  · simp [bitVector,eq]

example : Triangular.normal pairedSpace 2 (bitVector 1)=bitVector 0 := by
  apply Triangular.normal_unique (bit_below (by decide)) (bit_below (by decide)) bit0_reduced
  exact Or.inr (Triangular.add_comm _ _)

def main : IO Unit := do
  -- The first two admitted axioms can actually be replayed.
  let ss : List Step := [.input 0,.input 1,.add 0 1,.multiply 0 ⟨0,false⟩]
  let some rows := replay 4 2 twoClauses ss [] | throw (IO.userError "legal replay rejected")
  unless rows.length==4 && rows.all (degreeOK 4 2) && !Calculus.verify 4 2 twoClauses ss do
    throw (IO.userError "expansion invariant regression")
  unless !(detect 4 2 twoClauses) do throw (IO.userError "unexpected closure refutation")
  IO.println s!"{rows.length} legal degree-two rows; exact closure detector does not refute."
  for n in List.range 7 do
    let ws := ParityProjection.words n
    let ranks := ws.map (monomialRank n)
    unless ranks.eraseDups.length==ws.length do throw (IO.userError "rank collision")
    for s in ws do
      for d in List.range (n+1) do
        unless (monomialRank n s<degreePrefix n d)==(weight s≤d) do
          throw (IO.userError "degree prefix mismatch")
  IO.println "127 monomial ranks, 769 degree-prefix comparisons (widths zero through six)."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.main
