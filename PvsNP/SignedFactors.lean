import PvsNP.SignedDomains

/-! A direct-product law for the signed coverage transform. Disjoint
sets of clause and variable coordinates can be counted independently;
the product has no exponential cross-component enumeration. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

theorem signed_split (m k : Nat) (f : Bits → Int) :
    signed (m+k) f=signed m (fun s => signed k (fun t => f (s++t))) := by
  induction m generalizing f with
  | zero => simp [signed]
  | succ m ih =>
    rw [Nat.add_comm (m+1) k,Nat.add_succ,Nat.add_comm k m]
    simp only [signed,ih,List.cons_append]

theorem disjoint_append {a b s t : Bits} (len : a.length=s.length) :
    disjoint (a++b) (s++t)=(disjoint a s && disjoint b t) := by
  induction a generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons x xs => simp at len
  | cons x xs ih =>
    cases s with
    | nil => simp at len
    | cons y ys =>
      simp only [List.cons_append,disjoint]
      rw [ih (by simpa using len),Bool.and_assoc]

def padRight (k : Nat) (r : Row) : Row :=
  (r.1++List.replicate k false,r.2++List.replicate k false)

def padLeft (m : Nat) (r : Row) : Row :=
  (List.replicate m false++r.1,List.replicate m false++r.2)

def block (m k : Nat) (rs qs : List Row) : List Row :=
  rs.map (padRight k)++qs.map (padLeft m)

theorem available_right {m k : Nat} {r : Row} {s t : Bits}
    (l : r.1.length=m) (h : r.2.length=m)
    (ls : s.length=m) (lt : t.length=k) :
    available (padRight k r) (s++t)=available r s := by
  unfold available
  change indicator (disjoint (r.1++List.replicate k false) (s++t))+
    indicator (disjoint (r.2++List.replicate k false) (s++t))=
    indicator (disjoint r.1 s)+indicator (disjoint r.2 s)
  rw [disjoint_append (l.trans ls.symm),disjoint_append (h.trans ls.symm),
      ←lt,disjoint_zero]
  simp

theorem available_left {m : Nat} {r : Row} {s t : Bits}
    (ls : s.length=m) :
    available (padLeft m r) (s++t)=available r t := by
  unfold available
  change indicator (disjoint (List.replicate m false++r.1) (s++t))+
    indicator (disjoint (List.replicate m false++r.2) (s++t))=
    indicator (disjoint r.1 t)+indicator (disjoint r.2 t)
  rw [disjoint_append (by simp [ls]),disjoint_append (by simp [ls]),←ls,disjoint_zero]
  simp

theorem event_block {m k : Nat} {rs qs : List Row} {s t : Bits}
    (rect : Rectangular m rs) (ls : s.length=m) (lt : t.length=k) :
    eventCount (block m k rs qs) (s++t)=eventCount rs s*eventCount qs t := by
  unfold eventCount block
  rw [List.map_append,List.prod_append,List.map_map,List.map_map]
  have a : (rs.map (fun r => available (padRight k r) (s++t)))=
      rs.map (fun r => available r s) := by
    apply List.map_congr_left
    intro r hr
    exact available_right (rect r hr).1 (rect r hr).2 ls lt
  have b : (qs.map (fun r => available (padLeft m r) (s++t)))=
      qs.map (fun r => available r t) := by
    apply List.map_congr_left
    intro r _
    exact available_left ls
  simp [Function.comp_def,a,b]

theorem algebraic_factor {m k : Nat} {rs qs : List Row}
    (rect : Rectangular m rs) :
    algebraicCount (m+k) (block m k rs qs)=algebraicCount m rs*algebraicCount k qs := by
  unfold algebraicCount
  rw [signed_split]
  have outer (s : Bits) (ls : s.length=m) :
      signed k (fun t => eventCount (block m k rs qs) (s++t))=
        eventCount rs s*signed k (eventCount qs) := by
    rw [←signed_mul]
    exact signed_congr k (fun t lt => event_block rect ls lt)
  rw [signed_congr m outer]
  have turn (s : Bits) : eventCount rs s*signed k (eventCount qs)=
      signed k (eventCount qs)*eventCount rs s := Int.mul_comm .. 
  rw [signed_congr m (fun s _ => turn s),signed_mul,Int.mul_comm]

theorem block_rect {m k : Nat} {rs qs : List Row}
    (rect : Rectangular m rs) (rect' : Rectangular k qs) :
    Rectangular (m+k) (block m k rs qs) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp [padRight,(rect v hv).1,(rect v hv).2]
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp [padLeft,(rect' v hv).1,(rect' v hv).2]

theorem count_factor {m k : Nat} {rs qs : List Row}
    (rect : Rectangular m rs) (rect' : Rectangular k qs) :
    modelCount (m+k) (block m k rs qs)=modelCount m rs*modelCount k qs := by
  rw [←algebraic_exact rect,←algebraic_exact rect',
    ←algebraic_exact (block_rect rect rect'),algebraic_factor rect]

theorem fast_factor {m k : Nat} {rs qs : List Row}
    (rect : Rectangular m rs) (rect' : Rectangular k qs) :
    fastCount (m+k) (block m k rs qs)=fastCount m rs*fastCount k qs := by
  rw [fastCount_exact (block_rect rect rect'),fastCount_exact rect,
    fastCount_exact rect',algebraic_factor rect]

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

/-- No variable in the supplied order occurs in this formula. -/
def Absent (f : Formula) (order : List Nat) : Prop :=
  ∀ i∈order, ∀ c∈f, ∀ l∈c, l.index≠i

theorem zero_vector {f : Formula} {order : List Nat} (h : Absent f order)
    {i : Nat} (hi : i∈order) (b : Bool) :
    vector f i b=List.replicate f.length false := by
  have eq : vector f i b=f.map (fun _ => false) := by
    unfold vector
    apply List.map_congr_left
    intro c hc
    cases e : hitAt c i b
    · rfl
    · exfalso
      obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp e
      change (l.index==i && l.positive==b)=true at eq
      simp at eq
      have same : l.index=i := eq.1
      exact h i hi c hc l hl same
  rw [eq]
  clear eq h
  induction f with
  | nil => rfl
  | cons c f ih => simp [ih,List.replicate_succ]

theorem vector_append (f g : Formula) (i : Nat) (b : Bool) :
    vector (f++g) i b=vector f i b++vector g i b := by simp [vector]

theorem compile_block {f g : Formula} {p q : List Nat}
    (left : Absent g p) (right : Absent f q) :
    compile (f++g) (p++q)=
      block f.length g.length (compile f p) (compile g q) := by
  unfold compile block
  simp only [List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp [padRight,vector_append,zero_vector left hi]
  · apply List.map_congr_left
    intro i hi
    simp [padLeft,vector_append,zero_vector right hi]

/-- Independent variable orders and clause blocks admit exact model
counting by two smaller transforms, even before any further pruning. -/
theorem cnf_factor {f g : Formula} {p q : List Nat}
    (left : Absent g p) (right : Absent f q) :
    fastCount (f++g).length (compile (f++g) (p++q))=
      fastCount f.length (compile f p)*fastCount g.length (compile g q) := by
  rw [List.length_append,compile_block left right,
    fast_factor (compile_rectangular f p) (compile_rectangular g q)]

theorem absent_of_disjoint {f : Formula} {p q : List Nat}
    (covers : Covers f q) (h : ∀ i∈p, i∉q) : Absent f p := by
  intro i hi c hc l hl e
  exact h i hi (e ▸ covers c hc l hl)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
