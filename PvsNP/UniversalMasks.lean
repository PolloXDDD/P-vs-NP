import PvsNP.ClauseBranches

/-! The small universal representation of a CNF does not make its
powerset reachability space small. On the explicit grid family, a
balanced cut has exponentially many distinct reachable masks. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching
open ParityProjection (words words_length words_nodup word_length)

theorem pack_congr {w : Nat} {ss tt : List (Fin w)} (h : Same ss tt) :
    pack ss=pack tt := by
  apply Fin.ext
  change (words w).idxOf (mask ss)=(words w).idxOf (mask tt)
  rw [mask_eq.mpr h]

theorem determinized_reaches_pack {w : Nat} (p : Program w) (mode : Bool)
    (i : Nat) (ss : List (Fin w)) (bs : Bits) :
    DecisionDiagram.run (determinize p mode) i (pack ss) bs=pack (run p i ss bs) := by
  induction bs generalizing i ss with
  | nil => rfl
  | cons b bs ih =>
    change DecisionDiagram.run (determinize p mode) (i+1)
      (pack (move p i (unpack w (pack ss)) b)) bs=pack (run p (i+1) (move p i ss b) bs)
    rw [pack_congr (move_congr p i (unpack_pack ss) b),ih]

theorem residual_pack {w : Nat} (p : Program w) (mode : Bool) (bs : Bits) :
    residualState (determinize p mode) bs=pack (reachable p bs) :=
  determinized_reaches_pack p mode 0 p.start bs

def graphMasks (es ms : List Edge) (pre post : List Nat) : List Bits :=
  let p := clauseProgram (graphFormula es) (pre++post)
  (words ms.length).map fun u =>
    mask (reachable p (pre.map (graphAssignment ms u)))

theorem graphMasks_length (es ms : List Edge) (pre post : List Nat) :
    (graphMasks es ms pre post).length=2^ms.length := by
  simp [graphMasks,words_length]

theorem graphMasks_exact_length {es ms : List Edge} {pre post : List Nat} {bs : Bits}
    (h : bs∈graphMasks es ms pre post) :
    bs.length=2*(graphFormula es).length := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  exact mask_length _

theorem graphMasks_nodup {es ms : List Edge} {pre post : List Nat}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (ac : Across pre post ms) (disj : ∀ i∈post, i∉pre)
    (ind : Induced es ms) (cover : Covers (graphFormula es) (pre++post)) :
    (graphMasks es ms pre post).Nodup := by
  let p := clauseProgram (graphFormula es) (pre++post)
  let d := determinize p true
  have correct : RepresentsGraph d es pre post := by
    intro a
    rw [←List.map_append,determinize_universal]
    exact clause_assignment cover a
  unfold graphMasks
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem (R := fun u v : Bits => u≠v) _ (words_nodup _)
  intro u v hu hv ne eq
  have h : Same (reachable p (pre.map (graphAssignment ms u)))
      (reachable p (pre.map (graphAssignment ms v))) := mask_eq.mp eq
  have e : residualState d (pre.map (graphAssignment ms u))=
      residualState d (pre.map (graphAssignment ms v)) := by
    rw [residual_pack,residual_pack,pack_congr h]
  exact ne (induced_state_injective ln rn ac disj ind correct
    (word_length hu) (word_length hv) e)

theorem grid_cover_parts {n : Nat} {pre post : List Nat}
    (order : Grid.Order n (pre++post)) :
    Covers (graphFormula (Grid.edges n)) (pre++post) := by
  intro c hc l hl
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  have bound := Grid.edge_endpoints he
  apply (order.2 _).mpr
  simp at hl
  rcases hl with rfl | rfl
  · exact bound.1
  · exact bound.2

theorem grid_masks_balanced {n : Nat} {pre post : List Nat}
    (positive : 0<n) (order : Grid.Order n (pre++post))
    (balanced : Grid.Balanced n (fun i => pre.contains i)) :
    ∃ masks : List Bits, masks.Nodup ∧ 2^((n+7)/8)≤masks.length ∧
      ∀ maskWord∈masks, ∃ prefixWord : Bits, prefixWord.length=pre.length ∧
        mask (reachable (clauseProgram (graphFormula (Grid.edges n))
          (pre++post)) prefixWord)=maskWord := by
  obtain ⟨v,h⟩ := Grid.balanced_mixed_axis positive balanced
  obtain ⟨p,hp⟩ := Grid.large_parity (Grid.mixedLines n
    (Grid.colorAt n (fun i => pre.contains i) v))
  let ms := Grid.selected n (fun i => pre.contains i) v p
  have ml : ms.length=(Grid.parityLines (Grid.mixedLines n
      (Grid.colorAt n (fun i => pre.contains i) v)) p).length :=
    List.length_map ..
  have big : (n+7)/8≤ms.length := by omega
  have indep := Grid.selected_independent n (fun i => pre.contains i) v p
  have disj : ∀ i∈post, i∉pre := by
    intro i hi hp
    exact (List.nodup_append.mp order.1).2.2 i hp i hi rfl
  have cover : ∀ i<n*n, i∈pre ∨ i∈post :=
    fun i hi => List.mem_append.mp ((order.2 i).mpr hi)
  have ac : Across pre post ms := Grid.selected_across cover
  have ind := independent_induced indep
    (fun _ h => (Grid.selected_edges h).1) (Grid.loopless n)
  refine ⟨graphMasks (Grid.edges n) ms pre post,
    graphMasks_nodup (independent_lefts indep) (independent_rights indep)
      ac disj ind (grid_cover_parts order),?_,?_⟩
  · rw [graphMasks_length]
    exact Nat.pow_le_pow_right (by decide) big
  · intro s hs
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨pre.map (graphAssignment ms u),by simp,rfl⟩

theorem grid_masks_all_orders {n : Nat} {order : List Nat}
    (hn : 2≤n) (valid : Grid.Order n order) :
    let t := n*n/2
    ∃ masks : List Bits, masks.Nodup ∧
      2^((n+7)/8)≤masks.length ∧
      ∀ s∈masks, ∃ prefixWord : Bits, prefixWord.length=t ∧
        mask (reachable (clauseProgram (graphFormula (Grid.edges n)) order) prefixWord)=s := by
  let pre := order.take (n*n/2)
  let post := order.drop (n*n/2)
  have join : pre++post=order := List.take_append_drop ..
  have v : Grid.Order n (pre++post) := join.symm ▸ valid
  have len := Grid.order_length valid
  have pl : pre.length=n*n/2 := by simp [pre,List.length_take,len,Nat.div_le_self]
  have ql : post.length=n*n-n*n/2 := by simp [post,List.length_drop,len]
  have square : 4≤n*n := Nat.mul_le_mul hn hn
  have hp : n*n≤4*pre.length := by rw [pl]; omega
  have hq : n*n≤4*post.length := by rw [ql]; omega
  obtain ⟨m,nd,low,all⟩ := grid_masks_balanced (by omega) v (Grid.balanced_of_parts v hp hq)
  rw [pl,join] at all
  exact ⟨m,nd,low,all⟩

end PvsNP.CNF.DecisionDiagram.Branching
