import PvsNP.ResolutionGrid

/-! The square-grid family has linearly many clauses in the number
of vertices, bounded initial width four, and unbounded required
resolution width. This is a proof-system obstruction, not an
unconditional lower bound on SAT running time. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth.Square
open DecisionDiagram.Grid (axisEdge axisEdges edges line_index other_index axisIndex lineCell cell)
open ParityProjection (parity)
open ResolutionWidth

theorem axis_nodup (n : Nat) (v : Bool) : (axisEdges n v).Nodup := by
  rw [axisEdges,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro r hr
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro c d hc hd ne eq
    have hrn := List.mem_range.mp hr
    have hcn := List.mem_range.mp hc
    have hdn := List.mem_range.mp hd
    have h := congrArg (fun p : Nat × Nat => axisIndex n (!v) p.1) eq
    change axisIndex n (!v) (lineCell n v r c)=axisIndex n (!v) (lineCell n v r d) at h
    rw [other_index v hrn (by omega),other_index v hrn (by omega)] at h
    exact ne h
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro r t hr ht ne x hx y hy eq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    have hrn := List.mem_range.mp hr
    have htn := List.mem_range.mp ht
    have hcn := List.mem_range.mp hc
    have hdn := List.mem_range.mp hd
    have h := congrArg (fun p : Nat × Nat => axisIndex n v p.1) eq
    change axisIndex n v (lineCell n v r c)=axisIndex n v (lineCell n v t d) at h
    rw [line_index v hrn (by omega),line_index v htn (by omega)] at h
    exact ne h

theorem edges_nodup (n : Nat) : (edges n).Nodup := by
  rw [edges,List.nodup_append]
  refine ⟨axis_nodup n false,axis_nodup n true,?_⟩
  intro x hx y hy eq
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t,ht,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
  have hrn := List.mem_range.mp hr
  have htn := List.mem_range.mp ht
  have hcn := List.mem_range.mp hc
  have hdn := List.mem_range.mp hd
  have left := congrArg (fun p : Nat × Nat => axisIndex n false p.1) eq
  have right := congrArg (fun p : Nat × Nat => axisIndex n false p.2) eq
  change axisIndex n false (lineCell n false r c)=axisIndex n false (lineCell n true t d) at left
  change axisIndex n false (lineCell n false r (c+1))=axisIndex n false (lineCell n true t (d+1)) at right
  rw [line_index false hrn (by omega),show false = !true from rfl,other_index true htn (by omega)] at left
  rw [line_index false hrn (by omega),show false = !true from rfl,other_index true htn (by omega)] at right
  omega

theorem endpoints_inj {n e f : Nat} (he : e∈(graph n).edges) (hf : f∈(graph n).edges)
    (eq : endpoints n e=endpoints n f) : e=f := by
  have el := List.mem_range.mp he
  have fl := List.mem_range.mp hf
  apply (List.Nodup.getElem_inj (edges_nodup n) (hi:=el) (hj:=fl)).mp
  simpa [endpoints,List.getElem?_eq_getElem el,List.getElem?_eq_getElem fl] using eq

theorem edge_diff {n : Nat} {p : Nat × Nat} (hp : p∈edges n) :
    p.2=p.1+1 ∨ p.2=p.1+n := by
  obtain ⟨v,r,c,_,_,rfl⟩ := DecisionDiagram.Grid.edge_spec hp
  cases v <;> simp [axisEdge,lineCell,cell,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def nearPairs (n v : Nat) : List (Nat × Nat) :=
  [(v,v+1),(v-1,v),(v,v+n),(v-n,v)]

theorem incidence_pair {n v e : Nat} (he : e∈(graph n).incidence v) :
    endpoints n e∈nearPairs n v := by
  obtain ⟨mem,hit⟩ := incidence_mem.mp he
  have diff := edge_diff (endpoints_mem mem)
  change (endpoints n e).1=v ∨ (endpoints n e).2=v at hit
  cases ep : endpoints n e with | mk a b =>
    simp only [ep] at hit diff
    rcases hit with rfl|rfl <;> rcases diff with h|h
    · simp [nearPairs,h]
    · simp [nearPairs,h]
    · have eq : a=b-1 := by omega
      simp [nearPairs,eq]
    · have eq : a=b-n := by omega
      simp [nearPairs,eq]

theorem degree_le (n v : Nat) : ((graph n).incidence v).length≤4 := by
  have nd : (((graph n).incidence v).map (endpoints n)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ((valid n).2.1.filter _)
    intro e f he hf ne eq
    exact ne (endpoints_inj (incidence_mem.mp he).1 (incidence_mem.mp hf).1 eq)
  have le := nd.length_le_of_subset (l₂:=nearPairs n v) (fun p hp => by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact incidence_pair he)
  simpa [nearPairs] using le

theorem forbid_length (is : List Nat) (w : Bits) : (Affine.forbid is w).length≤is.length := by
  induction is generalizing w with
  | nil => simp [Affine.forbid]
  | cons i is ih =>
    cases w with
    | nil => simp [Affine.forbid]
    | cons b w => simpa [Affine.forbid] using Nat.succ_le_succ (ih w)

theorem initial_width {n : Nat} {c : Clause} (hc : c∈(graph n).formula) :
    c.length≤4 := by
  obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hm
  exact Nat.le_trans (forbid_length _ _) (degree_le n v)

theorem formula_count (n : Nat) : (graph n).formula.length≤16*(n*n) := by
  have aux (vs : List Nat) :
      (vs.flatMap fun v => Affine.parityCNF ((graph n).incidence v) ((graph n).charge v)).length≤16*vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have deg := degree_le n v
      have bound := Nat.le_trans (Affine.parity_cnf_count ((graph n).incidence v) ((graph n).charge v))
        (Nat.pow_le_pow_right (by decide : 0<2) deg)
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simpa [Graph.formula,graph] using aux ((graph n).vertices)

/-- A refutation always exists by resolution completeness, but every
refutation must exceed any fixed width once the grid is large enough. -/
theorem no_fixed_width (k : Nat) :
    let n := 4*k+2
    ¬ Satisfiable (graph n).formula ∧
      (graph n).formula.length ≤ 16*(n*n) ∧
      (∀ c∈(graph n).formula,c.length≤4) ∧
      (∀ ss,ResolutionProof.verify (graph n).formula ss=true →
        ∃ t c,ResolutionProof.run (graph n).formula ss=some t ∧ c∈t ∧ k<width c) := by
  dsimp
  refine ⟨unsat (by omega),formula_count _,fun _ hc => initial_width hc,?_⟩
  intro ss h
  obtain ⟨t,c,ok,mem,le⟩ := width_lower (by omega) h
  exact ⟨t,c,ok,mem,by omega⟩

end PvsNP.CNF.ResolutionWidth.Square
