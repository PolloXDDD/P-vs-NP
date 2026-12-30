import PvsNP.ResidueAdaptive

/-! A scope-only transfer of the previous clique obstruction.
Even with small residues, compact input clauses and adaptive rank-one
compression, the current implementation materializes the projected
table before it can certify any compression of that table. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable

def scopeView (t : Factor) : InterfaceTable.Table := ⟨t.scope,[]⟩

theorem scope_view_scopes (fs : List Factor) :
    InterfaceTable.scopes (fs.map scopeView)=scopes fs := by
  simp only [InterfaceTable.scopes,scopes,List.flatMap_map]
  rfl

theorem scope_view_bucket (x : Nat) (fs : List Factor) :
    (bucket x fs).map scopeView=InterfaceTable.bucket x (fs.map scopeView) := by
  induction fs with
  | nil => rfl
  | cons t ts ih =>
    cases e : t.scope.contains x <;>
      simp [bucket,InterfaceTable.bucket,scopeView] at * <;> simp_all [scopeView]

theorem scope_view_boundary (x : Nat) (fs : List Factor) :
    InterfaceTable.boundary x (InterfaceTable.bucket x (fs.map scopeView))=
      boundary x (bucket x fs) := by
  rw [←scope_view_bucket]
  simp only [InterfaceTable.boundary,boundary,scope_view_scopes]

theorem scope_view_adj {n x y : Nat} (hx : x<n) (hy : y<n) :
    InterfaceTable.Adjacent ((compile (InterfaceTable.completePositive n)).map scopeView) x y := by
  let c : Clause := [⟨x,true⟩,⟨y,true⟩]
  have hc : c∈InterfaceTable.completePositive n :=
    List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩
  refine ⟨scopeView (clauseFactor c),List.mem_map.mpr ⟨clauseFactor c,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩,?_,?_⟩
  · simp [scopeView,clauseFactor,InterfaceTable.clauseScope,c]
  · simp [scopeView,clauseFactor,InterfaceTable.clauseScope,c]

theorem complete_positive_width {n x : Nat} (hx : x<n) :
    n≤width x (compile (InterfaceTable.completePositive n))+1 := by
  have h := InterfaceTable.clique_width (vs := List.range n) (x := x)
    List.nodup_range (fun y hy => scope_view_adj hx (List.mem_range.mp hy))
  rw [scope_view_boundary] at h
  simpa [width] using h

theorem complete_positive_projection_rows {n x : Nat} (hx : x<n) (p : Int) :
    2^(n-1)≤(project p x (bucket x (compile (InterfaceTable.completePositive n)))).rows.length := by
  rw [project_size]
  apply Nat.pow_le_pow_right (by decide)
  have h := complete_positive_width hx
  unfold width at h
  omega

theorem greedy_complete_positive_first_rows (n : Nat) (p : Int) :
    let fs := compile (InterfaceTable.completePositive (n+1))
    let b := bestVar fs 0 (List.range (n+1)).tail
    2^n≤(project p b (bucket b fs)).rows.length := by
  dsimp only
  let fs := compile (InterfaceTable.completePositive (n+1))
  let b := bestVar fs 0 (List.range (n+1)).tail
  have h := best_var_mem fs 0 (List.range (n+1)).tail
  have e : 0::(List.range (n+1)).tail=List.range (n+1) := by
    rw [List.range_succ_eq_map]
    rfl
  rw [e] at h
  have hb : b<n+1 := List.mem_range.mp h
  simpa [b,fs] using complete_positive_projection_rows hb p

end PvsNP.CNF.ResidueTable
