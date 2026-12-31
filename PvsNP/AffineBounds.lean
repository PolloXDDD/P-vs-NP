import PvsNP.AffineDecision

/-! Explicit structural bounds. These count Boolean row operations
and local truth-table probes; they are not an original-machine
polynomial-time theorem for unrestricted SAT. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

def stageAdds (rs : System) : Nat :=
  match select rs with
  | none => 0
  | some _ => (rs.filter head).length

theorem stage_adds_le (rs : System) : stageAdds rs≤rs.length := by
  unfold stageAdds
  split
  · omega
  · exact List.length_filter_le _ _

def rowAdds : Nat → System → Nat
  | 0,_ => 0
  | n+1,rs => stageAdds rs+rowAdds n (reduce rs (select rs))

theorem row_adds_bound (n : Nat) (rs : System) :
    rowAdds n rs≤n*rs.length := by
  induction n generalizing rs with
  | zero => simp [rowAdds]
  | succ n ih =>
    have h := ih (reduce rs (select rs))
    rw [reduce_length] at h
    have le := stage_adds_le rs
    simp only [rowAdds,Nat.succ_mul]
    omega

/-- Count an upper bound on processed coefficient and RHS bits for
every row addition, including padding. -/
def bitAdds : Nat → System → Nat
  | 0,_ => 0
  | n+1,rs => (n+2)*stageAdds rs+bitAdds n (reduce rs (select rs))

theorem bit_adds_bound (n : Nat) (rs : System) :
    bitAdds n rs≤(n+1)*(n*rs.length) := by
  induction n generalizing rs with
  | zero => simp [bitAdds]
  | succ n ih =>
    have h := ih (reduce rs (select rs))
    rw [reduce_length] at h
    have le := Nat.mul_le_mul_left (n+2) (stage_adds_le rs)
    have bound : (n+1)*(n*rs.length)≤(n+2)*(n*rs.length) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [bitAdds]
    have e : (n+1+1)*((n+1)*rs.length)=(n+2)*rs.length+(n+2)*(n*rs.length) := by
      change (n+2)*((n+1)*rs.length)=_
      rw [Nat.add_mul n 1,Nat.one_mul,Nat.mul_add,Nat.add_comm]
    rw [e]
    omega

theorem extract_group_count (cap n : Nat) (s : List Nat) (f : Formula) :
    (extractGroup cap n s f).length≤2 := by
  unfold extractGroup
  split
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · decide

theorem extract_group_rows (cap n : Nat) (ss : List (List Nat)) (f : Formula) :
    (ss.flatMap fun s => extractGroup cap n s f).length≤2*ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have h := extract_group_count cap n s f
    omega

theorem scopes_count (f : Formula) : (scopes f).length≤f.length := by
  unfold scopes
  have e := (PvsNP.CutRank.nodup_unique (f.map scope)).length_le_of_subset (fun x hx => List.mem_eraseDups.mp hx)
  simpa using e

theorem extract_count (cap n : Nat) (f : Formula) :
    (extract cap n f).length≤2*f.length :=
  Nat.le_trans (extract_group_rows cap n _ f) (Nat.mul_le_mul_left _ (scopes_count f))

/-- A conservative count of local truth-table rows tested for both
right-hand sides (short-circuiting can use fewer). -/
def probeRows (cap : Nat) : List (List Nat) → Nat
  | [] => 0
  | s::ss => (if s.length≤cap then 2*2^s.length else 0)+probeRows cap ss

theorem probe_rows_bound (cap : Nat) (ss : List (List Nat)) :
    probeRows cap ss≤(2*2^cap)*ss.length := by
  induction ss with
  | nil => simp [probeRows]
  | cons s ss ih =>
    simp only [probeRows,List.length_cons,Nat.mul_succ]
    split
    next h =>
      have b := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) h)
      omega
    · omega

theorem extraction_probe_bound (cap : Nat) (f : Formula) :
    probeRows cap (scopes f)≤(2*2^cap)*f.length :=
  Nat.le_trans (probe_rows_bound cap _) (Nat.mul_le_mul_left _ (scopes_count f))

theorem extracted_row_adds (cap n : Nat) (f : Formula) :
    rowAdds n (extract cap n f)≤n*(2*f.length) :=
  Nat.le_trans (row_adds_bound n _) (Nat.mul_le_mul_left _ (extract_count cap n f))

/-- A plan with at most k free coordinates has at most 2^k candidates,
regardless of how many pivot coordinates it reconstructs. -/
theorem search_candidates {p : Plan} {k : Nat} (h : p.freeCount≤k) :
    (ParityProjection.words p.freeCount).length≤2^k := by
  rw [ParityProjection.words_length]
  exact Nat.pow_le_pow_right (by decide) h

end PvsNP.CNF.Affine
