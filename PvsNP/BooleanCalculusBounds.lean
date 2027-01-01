import PvsNP.BooleanCalculusReplay

/-! Every admitted row has at most the fixed-degree basis size.
Only references and literals appear in the proof instructions; the
checker reconstructs the rows rather than trusting supplied terms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus
open Degree

theorem reduced_count {n d : Nat} {p : Poly} (h : degreeOK n d (reduce p)=true) :
    (reduce p).length≤(n+1)^d := by
  have nd : ((reduce p).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact reduce_unique p
  have sub : (reduce p).map Prod.fst ⊆ basis n d := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨len,w⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)
    exact (mem_basis n d t.1).mpr ⟨beq_iff_eq.mp len,of_decide_eq_true w⟩
  have bound := Nat.le_trans (nd.length_le_of_subset sub) (basis_count n d)
  simpa using bound

theorem next_count {n d : Nat} {f : Formula} {rows : List Poly} {s : Step} {p : Poly}
    (h : next n d f rows s=some p) : p.length≤(n+1)^d := by
  unfold next at h
  cases e : raw n d f rows s with
  | none => simp [e] at h
  | some q =>
    rw [e] at h
    change (if degreeOK n d (reduce q) then some (reduce q) else none)=some p at h
    split at h
    next ok =>
      have eq := Option.some.inj h
      subst p
      exact reduced_count ok
    next => contradiction

theorem replay_count {n d : Nat} {f : Formula} {ss : List Step} {rows out : List Poly}
    (h : replay n d f ss rows=some out) : out.length=rows.length+ss.length := by
  induction ss generalizing rows with
  | nil => simp [replay] at h; simp [h]
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      have run : replay n d f ss (rows++[p])=some out := by simpa [e] using h
      rw [ih run]; simp; omega

theorem replay_row_bound {n d : Nat} {f : Formula} {ss : List Step} {rows out : List Poly}
    (h : replay n d f ss rows=some out) (b : ∀ p∈rows,p.length≤(n+1)^d) :
    ∀ p∈out,p.length≤(n+1)^d := by
  induction ss generalizing rows with
  | nil => simp [replay] at h; subst out; exact b
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      have run : replay n d f ss (rows++[p])=some out := by simpa [e] using h
      apply ih run
      intro q hq
      rcases List.mem_append.mp hq with old|new
      · exact b q old
      · have eq : q=p := by simpa using new
        subst q
        exact next_count e

theorem total_terms {n d : Nat} {f : Formula} {ss : List Step} {out : List Poly}
    (h : replay n d f ss []=some out) :
    (out.map List.length).sum≤ss.length*(n+1)^d := by
  have bound := replay_row_bound h (by simp)
  have len := replay_count h
  have aux (ps : List Poly) (b : ∀ p∈ps,p.length≤(n+1)^d) :
      (ps.map List.length).sum≤ps.length*(n+1)^d := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have head := b p (by simp)
      have tail := ih (fun q hq => b q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have r := aux out bound
  simpa [len] using r

end PvsNP.CNF.BooleanPolynomial.Calculus
