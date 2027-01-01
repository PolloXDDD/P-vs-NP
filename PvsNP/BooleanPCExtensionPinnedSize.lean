import PvsNP.BooleanPCExtensionPinned
import PvsNP.BooleanClosureProofSize

/-! Explicit polynomial-size certificates for the pinned-circuit
contradiction family. This is a structural proof-size theorem,
not a running-time guarantee for the exporter. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints)

theorem normal_row_length_bound {n d : Nat} {p : Poly}
    (norm : NormalRow p) (cap : degreeOK n d p=true) :
    p.length≤(basis n d).length := by
  let keys := p.map Prod.fst
  have nd : keys.Nodup := by
    unfold keys List.Nodup
    rw [List.pairwise_map]
    exact norm.1
  have sub : keys⊆basis n d := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact (mem_basis n d _).mpr ⟨degreeOK_fits cap t ht,(degreeOK_iff.mp cap).2 t ht⟩
  simpa [keys] using nd.length_le_of_subset sub

theorem sparse_trace_bound {n d : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) :
    sparseSize rows≤(basis n d).length*rows.length := by
  induction h with
  | nil => simp [sparseSize]
  | @snoc rows r prior _ cap norm ih =>
    have one := normal_row_length_bound norm cap
    simp only [sparseSize,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem replay_length_exact {n d : Nat} {f : Formula} {ss : List Step} {rows out : List Poly}
    (h : replay n d f ss rows=some out) : out.length=rows.length+ss.length := by
  induction ss generalizing rows with
  | nil => simp [replay] at h; subst out; simp
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      have run : replay n d f ss (rows++[p])=some out := by simpa [e] using h
      have len := ih run
      simp at len ⊢
      omega

theorem pinned_wrong_output_size {m start out : Nat} {gs : List Gate}
    (a : Nat→Bool) (wf : WellFormed start gs) (bound : start+gs.length≤m)
    (outlt : out<start+gs.length) :
    let f := wrongOutputFormula start a gs out++constraints start gs
    let B := (m+1)^3
    ∃ ss rows,Calculus.verify m 3 f ss=true ∧ replay m 3 f ss []=some rows ∧
      ss.length≤(B+1)*(B+3) ∧
      sparseSize rows≤B*((B+1)*(B+3)) ∧
      (rowsCode rows).length≤((m+1)*B+1)*((B+1)*(B+3)) := by
  let f := wrongOutputFormula start a gs out++constraints start gs
  let B := (m+1)^3
  let T := (B+1)*(B+3)
  obtain ⟨ss,ex,_⟩ := pinned_wrong_output_export a wf bound outlt
  have ok := export_verified ex
  have size := export_size ex
  have b := basis_count m 3
  have len : ss.length≤T := Nat.le_trans size
    (Nat.mul_le_mul (Nat.add_le_add_right b 1) (Nat.add_le_add_right b 3))
  obtain ⟨rows,run,trace⟩ := checked_refuting_trace ok
  have rl : rows.length=ss.length := by simpa using replay_length_exact run
  have sparse : sparseSize rows≤B*T := Nat.le_trans (sparse_trace_bound trace.1)
    (Nat.mul_le_mul b (rl ▸ len))
  have bits := rows_code_length (fun p hp => degreeOK_fits (trace.1.cap p hp))
  refine ⟨ss,rows,ok,run,len,sparse,?_⟩
  change (rowsCode rows).length≤((m+1)*B+1)*T
  rw [bits,Nat.add_mul ((m+1)*B) 1 T,Nat.one_mul]
  have mult := Nat.mul_le_mul_left (m+1) sparse
  rw [←Nat.mul_assoc] at mult
  have rl' : rows.length≤T := rl ▸ len
  exact Nat.add_le_add mult rl'

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
