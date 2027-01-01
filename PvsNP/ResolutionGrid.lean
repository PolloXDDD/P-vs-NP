import PvsNP.ResolutionTseitin
import PvsNP.GridWidth

/-! An explicit square-grid Tseitin family. Each edge is an ordinary
CNF variable, indexed by its position in the existing grid edge list.
The width lower bound applies to all numbered resolution proofs. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth
open DecisionDiagram (Edge)
open ParityProjection (parity)
namespace Square

def endpoints (n e : Nat) : Nat × Nat := ((PvsNP.CNF.DecisionDiagram.Grid.edges n)[e]?).getD (0,0)

def graph (n : Nat) : Graph :=
  ⟨List.range (n*n),List.range (PvsNP.CNF.DecisionDiagram.Grid.edges n).length,
    fun e => (endpoints n e).1,fun e => (endpoints n e).2,fun v => 0==v⟩

/-- Store the edge array once; this avoids rebuilding or traversing
the entire edge list for each endpoint lookup during enumeration. -/
def fastGraph (n : Nat) : Graph :=
  let es := PvsNP.CNF.DecisionDiagram.Grid.edges n |>.toArray
  ⟨List.range (n*n),List.range es.size,
    fun e => (es[e]?.getD (0,0)).1,fun e => (es[e]?.getD (0,0)).2,fun v => 0==v⟩

theorem fast_graph_exact (n : Nat) : fastGraph n=graph n := by
  simp [fastGraph,graph,endpoints,List.getElem?_toArray]

theorem endpoints_mem {n e : Nat} (he : e∈(graph n).edges) :
    endpoints n e∈PvsNP.CNF.DecisionDiagram.Grid.edges n := by
  have lt := List.mem_range.mp he
  simp [endpoints,List.getElem?_eq_getElem lt,List.getElem_mem]

theorem edge_index {n : Nat} {p : Nat × Nat} (hp : p∈PvsNP.CNF.DecisionDiagram.Grid.edges n) :
    ∃ e∈(graph n).edges, endpoints n e=p := by
  obtain ⟨e,lt,eq⟩ := List.getElem_of_mem hp
  exact ⟨e,List.mem_range.mpr lt,by simp [endpoints,List.getElem?_eq_getElem lt,eq]⟩

theorem valid (n : Nat) : (graph n).Valid := by
  refine ⟨List.nodup_range,List.nodup_range,?_⟩
  intro e he
  have mem := endpoints_mem he
  obtain ⟨l,r⟩ := PvsNP.CNF.DecisionDiagram.Grid.edge_endpoints mem
  exact ⟨List.mem_range.mpr l,List.mem_range.mpr r,PvsNP.CNF.DecisionDiagram.Grid.loopless _ _ mem⟩

theorem odd {n : Nat} (pos : 0<n) : parity ((graph n).vertices.map (graph n).charge)=true := by
  apply parity_mark
  · exact List.nodup_range
  · apply List.mem_range.mpr
    exact Nat.mul_pos pos pos

theorem unsat {n : Nat} (pos : 0<n) : ¬ Satisfiable (graph n).formula :=
  odd_unsat (valid n) (odd pos)

theorem boundary_index {n : Nat} {s : List Nat} {p : Nat × Nat}
    (hp : p∈PvsNP.CNF.DecisionDiagram.Grid.edges n) (hne : s.contains p.1≠s.contains p.2) :
    ∃ e∈(graph n).boundary s, endpoints n e=p := by
  obtain ⟨e,he,eq⟩ := edge_index hp
  refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,eq⟩
  change (s.contains (endpoints n e).1 != s.contains (endpoints n e).2)=true
  simpa [eq] using hne

theorem no_cross_uniform {n : Nat} (pos : 0<n) (s : List Nat)
    (no : ∀ e, e∉(graph n).boundary s) :
    ∀ x<n*n, s.contains x=s.contains 0 := by
  have eqaxis (v : Bool) (r c : Nat) (hr : r<n) (hc : c+1<n) :
      s.contains (PvsNP.CNF.DecisionDiagram.Grid.lineCell n v r c)=s.contains (PvsNP.CNF.DecisionDiagram.Grid.lineCell n v r (c+1)) := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨e,he,_⟩ := boundary_index (PvsNP.CNF.DecisionDiagram.Grid.axis_mem hr hc) ne
    exact no e he
  intro x hx
  let r := x/n
  let c := x%n
  have hr : r<n := (Nat.div_lt_iff_lt_mul pos).mpr hx
  have hc : c<n := Nat.mod_lt _ pos
  have repr : PvsNP.CNF.DecisionDiagram.Grid.cell n r c=x := by
    unfold PvsNP.CNF.DecisionDiagram.Grid.cell r c
    exact Nat.div_add_mod x n
  have hrow := PvsNP.CNF.DecisionDiagram.Grid.constant_on_range (fun j => s.contains (PvsNP.CNF.DecisionDiagram.Grid.lineCell n false r j)) n
    (fun j hj => eqaxis false r j hr hj) c hc
  have hcol := PvsNP.CNF.DecisionDiagram.Grid.constant_on_range (fun j => s.contains (PvsNP.CNF.DecisionDiagram.Grid.lineCell n true 0 j)) n
    (fun j hj => eqaxis true 0 j pos hj) r hr
  change s.contains (PvsNP.CNF.DecisionDiagram.Grid.cell n r c)=s.contains (PvsNP.CNF.DecisionDiagram.Grid.cell n r 0) at hrow
  change s.contains (PvsNP.CNF.DecisionDiagram.Grid.cell n r 0)=s.contains (PvsNP.CNF.DecisionDiagram.Grid.cell n 0 0) at hcol
  rw [repr] at hrow
  simpa [PvsNP.CNF.DecisionDiagram.Grid.cell] using hrow.trans hcol

theorem connected (n : Nat) : (graph n).Connected := by
  intro s nd sub pos proper
  have posn : 0<n := by
    cases n with
    | zero => simp [graph] at proper
    | succ => omega
  apply Classical.byContradiction
  intro no
  have uniform := no_cross_uniform posn s (fun e h => no ⟨e,h⟩)
  have existsIn : ∃ x, x∈s := by
    cases s <;> simp_all
  obtain ⟨x,hx⟩ := existsIn
  have yes := uniform x (List.mem_range.mp (sub hx))
  rw [List.contains_iff_mem.mpr hx] at yes
  have all : (graph n).vertices ⊆ s := by
    intro y hy
    apply List.contains_iff_mem.mp
    exact (uniform y (List.mem_range.mp hy)).trans yes.symm
  have le := List.nodup_range.length_le_of_subset all
  simp [graph] at le proper
  omega

/-- Counting vertices by rows is equivalent to counting numeric
indices in the range. No approximation of the cut density is used. -/
def colored (n : Nat) (a : Nat → Bool) : List Nat :=
  ((List.range n).flatMap fun r => ((List.range n).filter fun c => a (PvsNP.CNF.DecisionDiagram.Grid.cell n r c)).map (PvsNP.CNF.DecisionDiagram.Grid.cell n r))

theorem colored_length (n : Nat) (a : Nat → Bool) :
    (colored n a).length=PvsNP.CNF.DecisionDiagram.Grid.coloredCount n (PvsNP.CNF.DecisionDiagram.Grid.colorAt n a false) := by
  unfold colored PvsNP.CNF.DecisionDiagram.Grid.coloredCount
  simp only [List.length_flatMap,List.length_map]
  rfl

theorem colored_mem {n : Nat} {a : Nat → Bool} {x : Nat} (hx : x<n*n) (yes : a x=true) :
    x∈colored n a := by
  have pos : 0<n := by cases n <;> simp_all
  let r := x/n
  let c := x%n
  have hr : r<n := (Nat.div_lt_iff_lt_mul pos).mpr hx
  have hc : c<n := Nat.mod_lt _ pos
  have eq : PvsNP.CNF.DecisionDiagram.Grid.cell n r c=x := by
    unfold PvsNP.CNF.DecisionDiagram.Grid.cell r c
    exact Nat.div_add_mod x n
  exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,
    List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr hc,by simpa [eq] using yes⟩,eq⟩⟩

theorem balanced {n : Nat} {s : List Nat} (nd : s.Nodup) (sub : s ⊆ (graph n).vertices)
    (lo : n*n≤4*s.length) (hi : 4*s.length≤3*(n*n)) :
    PvsNP.CNF.DecisionDiagram.Grid.Balanced n (fun i => s.contains i) := by
  have a : s.length≤(colored n fun i => s.contains i).length := by
    apply nd.length_le_of_subset
    intro x hx
    exact colored_mem (List.mem_range.mp (sub hx)) (List.contains_iff_mem.mpr hx)
  let outside := (List.range (n*n)).filter fun i => !s.contains i
  have b : outside.length≤(colored n fun i => !s.contains i).length := by
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro x hx
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hx
    exact colored_mem (List.mem_range.mp mem) yes
  have part : s.length≤((List.range (n*n)).filter fun i => s.contains i).length := by
    apply nd.length_le_of_subset
    intro x hx
    exact List.mem_filter.mpr ⟨sub hx,List.contains_iff_mem.mpr hx⟩
  have rev : ((List.range (n*n)).filter fun i => s.contains i).length≤s.length := by
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have sum : ((List.range (n*n)).filter fun i => s.contains i).length+outside.length=n*n := by
    have h := DecisionDiagram.partition_length (fun i : Nat => s.contains i) (List.range (n*n))
    simpa [outside] using h
  rw [colored_length] at a
  rw [colored_length] at b
  change n*n≤4*PvsNP.CNF.DecisionDiagram.Grid.coloredCount n (PvsNP.CNF.DecisionDiagram.Grid.colorAt n (fun i => s.contains i) false) ∧
    n*n≤4*PvsNP.CNF.DecisionDiagram.Grid.coloredCount n (PvsNP.CNF.DecisionDiagram.Grid.colorAt n (fun i => !s.contains i) false)
  omega

theorem mixed_boundary {n : Nat} (s : List Nat) (v : Bool) :
    (PvsNP.CNF.DecisionDiagram.Grid.mixedLines n (PvsNP.CNF.DecisionDiagram.Grid.colorAt n (fun i => s.contains i) v)).length≤
      ((graph n).boundary s).length := by
  classical
  let rs := PvsNP.CNF.DecisionDiagram.Grid.mixedLines n (PvsNP.CNF.DecisionDiagram.Grid.colorAt n (fun i => s.contains i) v)
  have spec (r : Nat) (hr : r∈rs) :
      ∃ e∈(graph n).boundary s,
        PvsNP.CNF.DecisionDiagram.Grid.axisIndex n v (endpoints n e).1=r := by
    obtain ⟨rlt,hm⟩ := List.mem_filter.mp hr
    obtain ⟨c,hc,ne⟩ := PvsNP.CNF.DecisionDiagram.Grid.mixed_crossing hm
    have hrn := List.mem_range.mp rlt
    obtain ⟨e,he,eq⟩ := boundary_index (PvsNP.CNF.DecisionDiagram.Grid.axis_mem hrn hc) ne
    refine ⟨e,he,?_⟩
    rw [eq]
    exact PvsNP.CNF.DecisionDiagram.Grid.line_index v hrn (by omega)
  let edgeFor (r : Nat) := if h : r∈rs then Classical.choose (spec r h) else 0
  have es (r : Nat) (hr : r∈rs) :
      edgeFor r∈(graph n).boundary s ∧
      PvsNP.CNF.DecisionDiagram.Grid.axisIndex n v (endpoints n (edgeFor r)).1=r := by
    simpa [edgeFor,hr] using Classical.choose_spec (spec r hr)
  have nd : (rs.map edgeFor).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_range.filter _)
    intro r t hr ht ne same
    have l := (es r hr).2
    have h := (es t ht).2
    rw [same,h] at l
    exact ne l.symm
  have le := nd.length_le_of_subset (l₂:=(graph n).boundary s) (fun e he => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact (es r hr).1)
  simpa [rs] using le

/-- Every checked ordinary resolution proof of the odd-charge
n×n grid, n≥2, contains a clause with at least ceil(n/4)
distinct edge variables. -/
theorem width_lower {n : Nat} (hn : 2≤n) {ss : List ResolutionProof.Step}
    (h : ResolutionProof.verify (graph n).formula ss=true) :
    ∃ t c, ResolutionProof.run (graph n).formula ss=some t ∧ c∈t ∧ n≤4*width c := by
  let k := n*n/3
  have n2 : 4≤n*n := Nat.le_trans (by decide : 4≤2*2) (Nat.mul_le_mul hn hn)
  have one : 1≤k := by dsimp [k]; omega
  have large : 2*k<(graph n).vertices.length := by simp [graph,k]; omega
  obtain ⟨t,c,s,runok,hc,nd,sub,lo,hi,w⟩ :=
    graph_refutation_width (valid n) (connected n) one large h
  have lower : n*n≤4*s.length := by dsimp [k] at lo; omega
  have upper : 4*s.length≤3*(n*n) := by dsimp [k] at hi; omega
  obtain ⟨v,hv⟩ := PvsNP.CNF.DecisionDiagram.Grid.balanced_mixed_axis (by omega) (balanced nd sub lower upper)
  have bound := mixed_boundary (n:=n) s v
  exact ⟨t,c,runok,hc,by omega⟩

end Square
end PvsNP.CNF.ResolutionWidth
