import PvsNP.MatchingWidth

/-! Induced matchings across a variable cut give a residual-state
lower bound even for positive 2-CNF. The surrounding graph may contain
arbitrary other edges; all vertices outside the matching are set true. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram
open Residual (satisfies)
open ParityProjection (words words_length words_nodup word_length)

abbrev Edge := Nat × Nat

def graphFormula (es : List Edge) : Formula :=
  es.map fun (x,y) => [⟨x,true⟩,⟨y,true⟩]

theorem graph_exact (es : List Edge) (a : Nat → Bool) :
    satisfies a (graphFormula es) ↔
      ∀ e∈es, a e.1=true ∨ a e.2=true := by
  constructor
  · intro h e he
    have hc := h _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    obtain ⟨l,hl,yes⟩ := hc
    simp at hl
    rcases hl with rfl | rfl
    · exact .inl yes
    · exact .inr yes
  · intro h c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    rcases h e he with h₁ | h₂
    · exact ⟨⟨e.1,true⟩,by simp,h₁⟩
    · exact ⟨⟨e.2,true⟩,by simp,h₂⟩

def lefts (ms : List Edge) : List Nat := ms.map Prod.fst
def rights (ms : List Edge) : List Nat := ms.map Prod.snd

def endpoint (ms : List Edge) (i : Nat) : Prop :=
  i∈lefts ms ∨ i∈rights ms

def Induced (es ms : List Edge) : Prop :=
  (∀ e∈ms, e∈es ∨ (e.2,e.1)∈es) ∧
  (∀ e∈es, endpoint ms e.1 → endpoint ms e.2 →
    e∈ms ∨ (e.2,e.1)∈ms)

def Across (pre post : List Nat) (ms : List Edge) : Prop :=
  (∀ e∈ms, e.1∈pre ∧ e.2∈post)

theorem paired_decode_eq {ms : List Edge} {w : Bits}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (len : w.length=ms.length) {e : Edge} (he : e∈ms) :
    InterfaceTable.decode (lefts ms) w e.1=
      InterfaceTable.decode (rights ms) w e.2 := by
  induction ms generalizing w with
  | nil => simp at he
  | cons p ps ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      rcases List.mem_cons.mp he with rfl | tail
      · simp [lefts,rights,InterfaceTable.decode]
      · have leftNd : ¬p.1∈lefts ps ∧ (lefts ps).Nodup := by
          simpa [lefts] using ln
        have rightNd : ¬p.2∈rights ps ∧ (rights ps).Nodup := by
          simpa [rights] using rn
        have leftNe : e.1≠p.1 := fun h => leftNd.1
          (h ▸ List.mem_map.mpr ⟨e,tail,rfl⟩)
        have rightNe : e.2≠p.2 := fun h => rightNd.1
          (h ▸ List.mem_map.mpr ⟨e,tail,rfl⟩)
        have l : bs.length=ps.length := by simpa using len
        change (if e.1=p.1 then b else InterfaceTable.decode (lefts ps) bs e.1)=
          (if e.2=p.2 then b else InterfaceTable.decode (rights ps) bs e.2)
        simpa [leftNe,rightNe] using ih leftNd.2 rightNd.2 l tail

theorem across_disjoint {pre post : List Nat} {ms : List Edge}
    (ac : Across pre post ms) (disj : ∀ i∈post, i∉pre)
    {i : Nat} (h : i∈rights ms) : i∉lefts ms := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  intro m
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp m
  exact disj e.2 (ac e he).2 (eq ▸ (ac f hf).1)

def graphAssignment (ms : List Edge) (w : Bits) (i : Nat) : Bool :=
  if i∈lefts ms then InterfaceTable.decode (lefts ms) w i
  else if i∈rights ms then !(InterfaceTable.decode (rights ms) w i)
  else true

theorem graph_pair_values {ms : List Edge} {w : Bits} {e : Edge}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (len : w.length=ms.length)
    (disj : ∀ i∈rights ms, i∉lefts ms) (he : e∈ms) :
    graphAssignment ms w e.1=InterfaceTable.decode (lefts ms) w e.1 ∧
      graphAssignment ms w e.2= !(InterfaceTable.decode (lefts ms) w e.1) := by
  have hl : e.1∈lefts ms := List.mem_map.mpr ⟨e,he,rfl⟩
  have hr : e.2∈rights ms := List.mem_map.mpr ⟨e,he,rfl⟩
  have eq := paired_decode_eq ln rn len he
  simp [graphAssignment,hl,hr,disj _ hr,←eq]

theorem graph_pair_holds {ms : List Edge} {w : Bits} {e : Edge}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (len : w.length=ms.length)
    (disj : ∀ i∈rights ms, i∉lefts ms) (he : e∈ms) :
    graphAssignment ms w e.1=true ∨ graphAssignment ms w e.2=true := by
  obtain ⟨l,r⟩ := graph_pair_values ln rn len disj he
  rw [l,r]
  cases InterfaceTable.decode (lefts ms) w e.1 <;> simp

theorem graph_assignment_sat {es ms : List Edge} {w : Bits}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (len : w.length=ms.length) (disj : ∀ i∈rights ms, i∉lefts ms)
    (ind : Induced es ms) :
    satisfies (graphAssignment ms w) (graphFormula es) := by
  apply (graph_exact _ _).mpr
  intro e he
  by_cases h₁ : endpoint ms e.1
  · by_cases h₂ : endpoint ms e.2
    · rcases ind.2 e he h₁ h₂ with same | reverse
      · exact graph_pair_holds ln rn len disj same
      · exact (graph_pair_holds ln rn len disj reverse).elim Or.inr Or.inl
    · have no : e.2∉lefts ms ∧ e.2∉rights ms := by
        simpa [endpoint] using h₂
      exact .inr (by simp [graphAssignment,no.1,no.2])
  · have no : e.1∉lefts ms ∧ e.1∉rights ms := by
      simpa [endpoint] using h₁
    exact .inl (by simp [graphAssignment,no.1,no.2])

def RepresentsGraph {w : Nat} (d : Diagram w) (es : List Edge)
    (pre post : List Nat) : Prop :=
  ∀ a : Nat → Bool, eval d ((pre.map a)++(post.map a))=true ↔
    satisfies a (graphFormula es)

theorem mixed_graph_sat {w : Nat} {d : Diagram w} {es : List Edge}
    {pre post : List Nat} {a b : Nat → Bool}
    (correct : RepresentsGraph d es pre post) (disj : ∀ i∈post, i∉pre)
    (same : residualState d (pre.map a)=residualState d (pre.map b))
    (sat : satisfies b (graphFormula es)) :
    satisfies (mixed pre a b) (graphFormula es) := by
  apply (correct _).mp
  rw [mixed_pre,mixed_post disj,same_state_same_suffix d (by simp) same]
  exact (correct _).mpr sat

theorem mixed_pair_implication {es ms : List Edge} {pre post : List Nat}
    {u v : Bits} {e : Edge}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (lu : u.length=ms.length) (lv : v.length=ms.length)
    (ac : Across pre post ms) (disj : ∀ i∈post, i∉pre)
    (ind : Induced es ms) (he : e∈ms)
    (sat : satisfies (mixed pre (graphAssignment ms u) (graphAssignment ms v))
      (graphFormula es)) :
    InterfaceTable.decode (lefts ms) v e.1=true →
      InterfaceTable.decode (lefts ms) u e.1=true := by
  have hd : ∀ i∈rights ms, i∉lefts ms :=
    fun _ h => across_disjoint ac disj h
  have ⟨l,_⟩ := graph_pair_values ln rn lu hd he
  have ⟨_,r⟩ := graph_pair_values ln rn lv hd he
  have ⟨hp,hs⟩ := ac e he
  have pair := ind.1 e he
  have h : mixed pre (graphAssignment ms u) (graphAssignment ms v) e.1=true ∨
      mixed pre (graphAssignment ms u) (graphAssignment ms v) e.2=true := by
    rcases pair with a | b
    · exact (graph_exact _ _).mp sat e a
    · exact ((graph_exact _ _).mp sat _ b).elim Or.inr Or.inl
  simp only [mixed,hp,disj _ hs,ite_true,ite_false,l,r] at h
  intro yes
  rcases h with h | h
  · exact h
  · simp [yes] at h

theorem induced_state_injective {w : Nat} {d : Diagram w}
    {es ms : List Edge} {pre post : List Nat}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (ac : Across pre post ms) (disj : ∀ i∈post, i∉pre)
    (ind : Induced es ms) (correct : RepresentsGraph d es pre post)
    {u v : Bits} (lu : u.length=ms.length) (lv : v.length=ms.length)
    (same : residualState d (pre.map (graphAssignment ms u))=
      residualState d (pre.map (graphAssignment ms v))) :
    u=v := by
  have hd : ∀ i∈rights ms, i∉lefts ms :=
    fun _ h => across_disjoint ac disj h
  have uSat := graph_assignment_sat ln rn lu hd ind
  have vSat := graph_assignment_sat ln rn lv hd ind
  have uv := mixed_graph_sat correct disj same vSat
  have vu := mixed_graph_sat correct disj same.symm uSat
  have eq : (lefts ms).map (InterfaceTable.decode (lefts ms) u)=
      (lefts ms).map (InterfaceTable.decode (lefts ms) v) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact Bool.eq_iff_iff.mpr
      ⟨mixed_pair_implication ln rn lv lu ac disj ind he vu,
        mixed_pair_implication ln rn lu lv ac disj ind he uv⟩
  have ul : u.length=(lefts ms).length := by simpa [lefts] using lu
  have vl : v.length=(lefts ms).length := by simpa [lefts] using lv
  rw [encode_decode ln ul,encode_decode ln vl] at eq
  exact eq

/-- A graph with k independent induced matching edges across a cut
    needs at least 2^k distinct states at that cut in any exact
    deterministic ordered diagram. -/
theorem induced_matching_width {w : Nat} (d : Diagram w)
    (es ms : List Edge) (pre post : List Nat)
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (ac : Across pre post ms) (disj : ∀ i∈post, i∉pre)
    (ind : Induced es ms) (correct : RepresentsGraph d es pre post) :
    2^ms.length≤w := by
  let states := fun u => residualState d (pre.map (graphAssignment ms u))
  have unique : ((words ms.length).map states).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (R := fun a b : Bits => a≠b) _ (words_nodup _)
    intro u v hu hv ne eq
    exact ne (induced_state_injective ln rn ac disj ind correct
      (word_length hu) (word_length hv) eq)
  have bound := List.Nodup.length_le_of_subset unique
    (l₂ := List.finRange w) (fun s _ => List.mem_finRange s)
  simpa [words_length] using bound

theorem graph_always_sat (es : List Edge) : Satisfiable (graphFormula es) :=
  ⟨fun _ => true,(graph_exact es (fun _ => true)).mpr (fun _ _ => .inl rfl)⟩

end PvsNP.CNF.DecisionDiagram
