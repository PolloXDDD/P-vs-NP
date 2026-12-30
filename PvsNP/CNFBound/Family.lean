import PvsNP.CNFBound.Patterns

/-!
Use k information bits per key. For each of the 2^k keys we forbid exactly
one k-bit payload by a clause of width 2k. Different tables have different
answers on the common family of 2k-bit assignment queries.
-/
set_option autoImplicit false
namespace PvsNP.CNFBound
open CNF Lookup

def tables (k : Nat) : Nat → List (List Bits)
  | 0 => [[]]
  | n+1 => (vectors k).flatMap fun b => (tables k n).map (b :: ·)

theorem table_count (k n : Nat) : (tables k n).length = 2^(k*n) := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    rw [tables,Control.length_flat (n:=(tables k n).length) (by intro; simp),
      vectors_length,ih,← Nat.pow_add,Nat.mul_succ,Nat.add_comm]

theorem table_unique (k n : Nat) : (tables k n).Nodup := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    rw [tables]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => map_unique ih (fun _ _ _ _ h => (List.cons.inj h).2),?_⟩
    apply (vectors_nodup k).imp
    intro a b ne u hu v hv e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact ne (List.cons.inj e).1

def Width (k : Nat) (xs : List Bits) : Prop := ∀ x ∈ xs, x.length = k

theorem table_shape {k n : Nat} {xs : List Bits} (h : xs ∈ tables k n) :
    xs.length = n ∧ Width k xs := by
  induction n generalizing xs with
  | zero =>
    simp only [tables,List.mem_singleton] at h
    simp [h,Width]
  | succ n ih =>
    obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    obtain ⟨len,w⟩ := ih ht
    refine ⟨by simp [len],fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h'
    · exact (mem_vectors _ _).mp hb
    · exact w y h'

theorem vector_width (k : Nat) : Width k (vectors k) :=
  fun _ h => (mem_vectors _ _).mp h

theorem Width.tail {k : Nat} {a : Bits} {as : List Bits} (h : Width k (a::as)) :
    Width k as := fun x hx => h x (List.mem_cons_of_mem _ hx)

def graph (keys vals : List Bits) : List Bits := List.zipWith (· ++ ·) keys vals

theorem graph_width {k : Nat} {keys vals : List Bits}
    (hk : Width k keys) (hv : Width k vals) : Width (2*k) (graph keys vals) := by
  induction keys generalizing vals with
  | nil => simp [Width,graph]
  | cons a as ih =>
    cases vals with
    | nil => simp [Width,graph]
    | cons b bs =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · rw [List.length_append,hk a List.mem_cons_self,hv b List.mem_cons_self,Nat.two_mul]
      · exact ih hk.tail hv.tail w h

theorem graph_key {k : Nat} {keys vals : List Bits} {a b : Bits} (hk : Width k keys)
    (len : a.length = k) (h : a ++ b ∈ graph keys vals) : a ∈ keys := by
  induction keys generalizing vals with
  | nil => simp [graph] at h
  | cons v vs ih =>
    cases vals with
    | nil => simp [graph] at h
    | cons w ws =>
      rcases List.mem_cons.mp h with e | e
      · exact List.mem_cons.mpr (.inl (List.append_inj_left e (len.trans (hk v List.mem_cons_self).symm)))
      · exact List.mem_cons_of_mem _ (ih hk.tail e)

theorem graph_injective {k : Nat} {keys xs ys : List Bits}
    (hk : Width k keys) (nd : keys.Nodup)
    (hx : xs.length = keys.length) (hy : ys.length = keys.length)
    (sub : ∀ w ∈ graph keys xs, w ∈ graph keys ys) : xs = ys := by
  induction keys generalizing xs ys with
  | nil => simp at hx hy; exact hx.trans hy.symm
  | cons a as ih =>
    obtain ⟨ha,nd'⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil => simp at hx
    | cons b bs =>
      cases ys with
      | nil => simp at hy
      | cons c cs =>
        have no (vs : List Bits) : a++b ∉ graph as vs :=
          fun h => ha (graph_key hk.tail (hk a List.mem_cons_self) h)
        have e := (List.mem_cons.mp (sub (a++b) List.mem_cons_self)).resolve_right (no cs)
        have bc : b = c := List.append_cancel_left e
        subst c
        refine congrArg (List.cons b) (ih hk.tail nd' (Nat.succ.inj hx) (Nat.succ.inj hy) ?_)
        intro w hw
        exact (List.mem_cons.mp (sub w (List.mem_cons_of_mem _ hw))).resolve_left
          (fun h => no bs (by rw [← show w=a++b from h]; exact hw))

def dataBits (k : Nat) (xs : List Bits) : Bits := formulaCode (exclude (graph (vectors k) xs))
def ask (p : Bits) : Bits := formulaCode (pin p)
def startSize (k : Nat) := 2^k * block (2*k)
def size (k : Nat) := startSize k + querySize (2*k)

theorem data_length {k : Nat} {xs : List Bits} (h : xs ∈ tables k (2^k)) :
    (dataBits k xs).length = startSize k := by
  obtain ⟨l,w⟩ := table_shape h
  rw [dataBits,exclude_size _ _ (graph_width (vector_width k) w)]
  simp [graph,vectors_length,l,startSize]

theorem code_length {k : Nat} {xs : List Bits} {p : Bits} (h : xs ∈ tables k (2^k))
    (hp : p.length = 2*k) : (dataBits k xs ++ ask p).length = size k := by
  rw [List.length_append,data_length h,ask,query_size,hp]
  rfl

theorem distinguish {k : Nat} {xs ys : List Bits} (hx : xs ∈ tables k (2^k))
    (hy : ys ∈ tables k (2^k))
    (same : ∀ p : Bits, p.length = 2*k →
      (LanguageOfCNF (dataBits k xs ++ ask p) ↔ LanguageOfCNF (dataBits k ys ++ ask p))) :
    xs = ys := by
  obtain ⟨lx,wx⟩ := table_shape hx
  obtain ⟨ly,wy⟩ := table_shape hy
  apply graph_injective (vector_width k) (vectors_nodup k) (by rwa [vectors_length]) (by rwa [vectors_length])
  intro p hp
  have len := graph_width (vector_width k) wx p hp
  have e := same p len
  unfold dataBits ask at e
  rw [membership _ _ (fun u hu => (graph_width (vector_width k) wx u hu).trans len.symm),
    membership _ _ (fun u hu => (graph_width (vector_width k) wy u hu).trans len.symm)] at e
  exact Classical.byContradiction fun no => e.mpr no hp

end PvsNP.CNFBound
