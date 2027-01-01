import PvsNP.AffineDualBounds

/-! Exact provenance size on the odd-charge square grid. Every
proper subset is satisfiable, so every contradictory selection from
the original equations needs all vertices. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth.ParityCert
open ParityProjection (parity)
open Affine.Dual (pick)

theorem pick_nodup {α : Type} {xs : List α} (nd : xs.Nodup) (mask : Bits) :
    (pick xs mask).Nodup := by
  induction xs generalizing mask with
  | nil => simp [pick]
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    cases mask with
    | nil => simp [pick]
    | cons b bs =>
      cases b
      · exact ih tail bs
      · exact List.nodup_cons.mpr ⟨fun h => no (Affine.Dual.pick_subset xs bs h),ih tail bs⟩

theorem square_selected_length {n : Nat} {mask : Bits}
    (cert : Affine.Dual.Certificate (matrix (Square.graph n).edges.length (squareClaims n)) mask) :
    (pick (squareClaims n) mask).length=n*n := by
  let g := Square.graph n
  let vs := pick g.vertices mask
  let m := g.edges.length
  have eq : pick (squareClaims n) mask=vs.map (fun v => (g.incidence v,g.charge v)) := by
    simp [squareClaims,Affine.Dual.pick_map,vs,g]
  have len : vs.length≤g.vertices.length := Affine.Dual.pick_length _ _
  have full : vs.length=g.vertices.length := by
    apply Nat.le_antisymm len
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨a,ha⟩ := proper_model (Square.valid n) (Square.connected n) vs
      (pick_nodup (Square.valid n).1 mask) (Affine.Dual.pick_subset _ _) lt
    have model : Affine.Model (pick (matrix m (squareClaims n)) mask) (Affine.read m a) := by
      rw [show pick (matrix m (squareClaims n)) mask=matrix m (pick (squareClaims n) mask) by
        simp [matrix,Affine.Dual.pick_map],matrix_model,eq]
      intro r hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      rw [square_scope]
      exact ha v hv
    exact Affine.contradiction_sound (Affine.Dual.selected_contradiction cert) _ model
  rw [eq,List.length_map,full]
  simp [g,Square.graph]

theorem square_generator_exists {n : Nat} (pos : 0<n) :
    ∃ mask, Affine.Dual.generate (Square.graph n).edges.length
      (matrix (Square.graph n).edges.length (squareClaims n))=some mask ∧
      (pick (squareClaims n) mask).length=n*n := by
  let g := Square.graph n
  let m := g.edges.length
  have no : ¬∃ a : Bits,a.length=m ∧ Affine.Model (matrix m (squareClaims n)) a := by
    rintro ⟨a,len,model⟩
    have mm : Affine.Model (matrix m (squareClaims n)) (Affine.read m (ParityProjection.value a)) := by
      simpa [Affine.read_roundtrip m a len] using model
    apply Square.unsat pos
    refine ⟨ParityProjection.value a,(graph_formula_exact g _).mpr ?_⟩
    intro v hv
    have h := (matrix_model m (squareClaims n) _).mp mm (g.incidence v,g.charge v)
      (List.mem_map.mpr ⟨v,hv,rfl⟩)
    rw [square_scope] at h
    exact h
  obtain ⟨mask,ok⟩ := (Affine.Dual.generate_iff_unsat (matrix_bounded m _)).mpr no
  exact ⟨mask,ok,square_selected_length (Affine.Dual.generated_certificate (matrix_bounded m _) ok)⟩

end PvsNP.CNF.ResolutionWidth.ParityCert
