import PvsNP.AffineProjectionFrontier

/-! Renumber free coordinates by their last use, so every expired
coordinate becomes a leading coordinate. A permutation theorem
validates the entire change of representation before projection. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words value parity)
open InterfaceTable (decode)

def reindex (is : List Nat) (w : Bits) : Bits := is.map (value w)

def reorderRow (n : Nat) (is : List Nat) (r : Row) : Row :=
  (reindex is (pad n r.1),r.2)

def reorderSystem (n : Nat) (is : List Nat) (rs : System) : System :=
  rs.map (reorderRow n is)

def reorderForms (n : Nat) (is : List Nat) (f : FormCNF) : FormCNF :=
  f.map fun c => c.map fun l => (reorderRow n is l.1,l.2)

theorem parity_perm {u v : Bits} (h : u.Perm v) : parity u=parity v := by
  induction h with
  | nil => rfl
  | cons b h ih => simp [parity,ih]
  | swap b c w => simp only [parity]; cases b <;> cases c <;> cases parity w <;> decide
  | trans p q ih ih' => exact ih.trans ih'

theorem dot_maps (is : List Nat) (u v : Bits) :
    dot (reindex is u) (reindex is v)=parity (is.map fun i => value u i && value v i) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [reindex,dot,parity] at *; exact ih

theorem reorder_dot {n : Nat} {is : List Nat} (hp : is.Perm (List.range n))
    {cs w : Bits} (hc : cs.length≤n) (hw : w.length=n) :
    dot (reindex is (pad n cs)) (reindex is w)=dot cs w := by
  rw [dot_maps,parity_perm (hp.map _),←dot_maps]
  change dot (read n (value (pad n cs))) (read n (value w))=dot cs w
  rw [read_roundtrip n _ (pad_length hc),read_roundtrip n _ hw,pad,dot_append_zeros]

theorem reorder_row_test {n : Nat} {is : List Nat} (hp : is.Perm (List.range n))
    {r : Row} {w : Bits} (hr : r.1.length≤n) (hw : w.length=n) :
    rowTest (reorderRow n is r) (reindex is w)=rowTest r w := by
  unfold rowTest reorderRow
  rw [reorder_dot hp hr hw]

theorem reorder_form_test {n : Nat} {is : List Nat} (hp : is.Perm (List.range n))
    {r : Row} {w : Bits} (hr : r.1.length≤n) (hw : w.length=n) :
    evalForm (reorderRow n is r) (reindex is w)=evalForm r w := by
  unfold evalForm reorderRow
  rw [reorder_dot hp hr hw]

theorem reorder_system_test {n : Nat} {is : List Nat} {rs : System} {w : Bits}
    (hp : is.Perm (List.range n)) (hr : Bounded n rs) (hw : w.length=n) :
    systemTest (reorderSystem n is rs) (reindex is w)=systemTest rs w := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (rowTest (reorderRow n is r) (reindex is w) &&
      systemTest (reorderSystem n is rs) (reindex is w))=(rowTest r w && systemTest rs w)
    rw [reorder_row_test hp (hr r (by simp)) hw,ih (fun r h => hr r (by simp [h]))]

theorem reorder_forms_test {n : Nat} {is : List Nat} {f : FormCNF} {w : Bits}
    (hp : is.Perm (List.range n)) (hf : FormBounded n f) (hw : w.length=n) :
    testForms (reorderForms n is f) (reindex is w)=testForms f w := by
  apply Bool.eq_iff_iff.mpr
  simp only [testForms,List.all_eq_true]
  constructor
  · intro m c hc
    have mem : c.map (fun l => (reorderRow n is l.1,l.2))∈reorderForms n is f :=
      List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (m _ mem)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    rw [show (reorderRow n is r.1,r.2).1=reorderRow n is r.1 from rfl,
      reorder_form_test hp (hf c hc r hr) hw] at eq
    exact List.any_eq_true.mpr ⟨r,hr,eq⟩
  · intro m c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (m d hd)
    exact List.any_eq_true.mpr ⟨(reorderRow n is l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,
      by simpa [reorder_form_test hp (hf d hd l hl) hw] using eq⟩

theorem reorder_len {n : Nat} {is : List Nat} (hp : is.Perm (List.range n)) (w : Bits) :
    (reindex is w).length=n := by
  simpa [reindex] using hp.length_eq

theorem reorder_system_bounded {n : Nat} {is : List Nat} (hp : is.Perm (List.range n)) (rs : System) :
    Bounded n (reorderSystem n is rs) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_of_eq (reorder_len hp _)

theorem reorder_forms_bounded {n : Nat} {is : List Nat} (hp : is.Perm (List.range n)) (f : FormCNF) :
    FormBounded n (reorderForms n is f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  exact Nat.le_of_eq (reorder_len hp _)

theorem reindex_injective {n : Nat} {is : List Nat} (hp : is.Perm (List.range n))
    {u v : Bits} (hu : u.length=n) (hv : v.length=n)
    (e : reindex is u=reindex is v) : u=v := by
  apply List.ext_getElem (hu.trans hv.symm)
  intro i hi hj
  have mem : i∈is := hp.mem_iff.mpr (List.mem_range.mpr (by omega))
  have pos : is.idxOf i<is.length := List.idxOf_lt_length_iff.mpr mem
  have eq := congrArg (fun w : Bits => w[is.idxOf i]?) e
  simp only [reindex,List.getElem?_map,List.getElem?_eq_getElem pos,List.getElem_idxOf,Option.map_some,Option.some.injEq] at eq
  simpa [value,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using eq

theorem decode_word {is : List Nat} {w : Bits} (nd : is.Nodup) (len : w.length=is.length) :
    is.map (InterfaceTable.decode is w)=w := by
  induction is generalizing w with
  | nil =>
    have e := List.length_eq_zero_iff.mp len
    subst w
    rfl
  | cons i is ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have nd' := List.nodup_cons.mp nd
      have wl : w.length=is.length := by simpa using len
      simp only [List.map_cons,InterfaceTable.decode,ite_true]
      congr 1
      apply Eq.trans _ (ih nd'.2 wl)
      apply List.map_congr_left
      intro j hj
      have ne : j≠i := fun e => nd'.1 (e ▸ hj)
      simp [ne]

theorem reindex_surjective {n : Nat} {is : List Nat} (hp : is.Perm (List.range n))
    {w : Bits} (len : w.length=n) :
    ∃ a : Bits,a.length=n ∧ reindex is a=w := by
  let f := InterfaceTable.decode is w
  refine ⟨read n f,read_length n f,?_⟩
  have eq : reindex is (read n f)=is.map f := by
    unfold reindex
    apply List.map_congr_left
    intro i hi
    exact read_value n f (List.mem_range.mp (hp.mem_iff.mp hi))
  rw [eq]
  exact decode_word (hp.nodup_iff.mpr List.nodup_range) (len.trans (by simpa using hp.length_eq.symm))

theorem reordered_count {n : Nat} {is : List Nat} {rs : System} {f : FormCNF}
    (hp : is.Perm (List.range n)) (hr : Bounded n rs) (hf : FormBounded n f) :
    countForms n (reorderSystem n is rs) (reorderForms n is f)=countForms n rs f := by
  rw [count_forms_exact (reorder_system_bounded hp rs) (reorder_forms_bounded hp f),count_forms_exact hr hf]
  let orig := accepted n rs f
  let moved := accepted n (reorderSystem n is rs) (reorderForms n is f)
  let mapped := orig.map (reindex is)
  have nd : orig.Nodup := (ParityProjection.words_nodup n).filter _
  have nd' : moved.Nodup := (ParityProjection.words_nodup n).filter _
  have inj : mapped.Nodup := by
    change (orig.map (reindex is)).Nodup
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply nd.imp_of_mem
    intro u v hu hv ne eq
    exact ne (reindex_injective hp (ParityProjection.word_length (List.mem_filter.mp hu).1)
      (ParityProjection.word_length (List.mem_filter.mp hv).1) eq)
  have memEq : ∀ w,w∈mapped ↔ w∈moved := by
    intro w
    constructor
    · intro hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      obtain ⟨mem,yes⟩ := List.mem_filter.mp ha
      have al := ParityProjection.word_length mem
      refine List.mem_filter.mpr ⟨by rw [←reorder_len hp a]; exact InterfaceTable.mem_words _,?_⟩
      rw [reorder_system_test hp hr al,reorder_forms_test hp hf al]
      exact yes
    · intro hw
      obtain ⟨mem,yes⟩ := List.mem_filter.mp hw
      obtain ⟨a,al,run⟩ := reindex_surjective hp (ParityProjection.word_length mem)
      apply List.mem_map.mpr
      refine ⟨a,List.mem_filter.mpr ⟨by rw [←al]; exact InterfaceTable.mem_words a,?_⟩,run⟩
      rw [←reorder_system_test hp hr al,←reorder_forms_test hp hf al,run]
      exact yes
  have len := Nat.le_antisymm (nd'.length_le_of_subset (fun a h => (memEq a).mpr h))
    (inj.length_le_of_subset (fun a h => (memEq a).mp h))
  simpa [orig,moved,mapped] using len

def usesColumn (i : Nat) (c : List FormLiteral) : Bool :=
  c.any fun l => value l.1.1 i

def lastUse (i : Nat) : FormCNF → Nat
  | [] => 0
  | c::f =>
    let t := lastUse i f
    if t=0 then if usesColumn i c then 1 else 0 else t+1

def expirationOrder (n : Nat) (f : FormCNF) : List Nat :=
  (List.range n).mergeSort (fun i j => lastUse i f≤lastUse j f)

theorem expiration_perm (n : Nat) (f : FormCNF) : (expirationOrder n f).Perm (List.range n) :=
  List.mergeSort_perm _ _

def orderedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  let is := expirationOrder n f
  Frontier.projectedCount n (reorderSystem n is rs) (reorderForms n is f)

theorem ordered_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    orderedCount n rs f=Int.ofNat (countForms n rs f) := by
  unfold orderedCount
  rw [Frontier.projected_count_exact (reorder_system_bounded (expiration_perm n f) rs)
    (reorder_forms_bounded (expiration_perm n f) f),reordered_count (expiration_perm n f) hr hf]

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

theorem last_use_tail (i : Nat) (c : List FormLiteral) (f : FormCNF) :
    lastUse i f=lastUse i (c::f)-1 := by
  change lastUse i f=(if lastUse i f=0 then if usesColumn i c then 1 else 0 else lastUse i f+1)-1
  by_cases e : lastUse i f=0
  · cases h : usesColumn i c <;> simp [e]
  · simp [e]

theorem last_use_zero (i : Nat) (f : FormCNF) :
    lastUse i f=0 ↔ ∀ c∈f,usesColumn i c=false := by
  induction f with
  | nil => simp [lastUse]
  | cons c f ih =>
    change (if lastUse i f=0 then if usesColumn i c then 1 else 0 else lastUse i f+1)=0 ↔ _
    by_cases e : lastUse i f=0
    · have tail := ih.mp e
      by_cases h : usesColumn i c=true
      · simp only [e,ite_true,h,Nat.one_ne_zero,false_iff]
        intro all
        have eq := all c (by simp)
        rw [h] at eq
        contradiction
      · have h' := Bool.eq_false_iff.mpr h
        simp only [e,ite_true,h',Bool.false_eq_true,ite_false]
        constructor
        · intro _ d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact h'
          · exact tail d hd
        · intro _; trivial
    · simp only [e,ite_false,Nat.add_one_ne_zero,false_iff]
      intro h
      exact e (ih.mpr (fun d hd => h d (by simp [hd])))


theorem expiration_sorted (n : Nat) (f : FormCNF) :
    (expirationOrder n f).Pairwise (fun i j => lastUse i f≤lastUse j f) := by
  have h := List.pairwise_mergeSort (le:=fun i j : Nat => lastUse i f≤lastUse j f)
    (fun a b c h k => by simp_all; omega) (fun a b => by simp; omega) (List.range n)
  exact h.imp (fun e => of_decide_eq_true e)

theorem expiration_tail_sorted {is : List Nat} {c : List FormLiteral} {f : FormCNF}
    (h : is.Pairwise (fun i j => lastUse i (c::f)≤lastUse j (c::f))) :
    is.Pairwise (fun i j => lastUse i f≤lastUse j f) := by
  apply h.imp
  intro i j e
  rw [last_use_tail i c f,last_use_tail j c f]
  omega

theorem expired_prefix {is : List Nat} {i : Nat} {f : FormCNF}
    (h : (i::is).Pairwise (fun a b => lastUse a f≤lastUse b f))
    (e : ∃ j∈is,lastUse j f=0) : lastUse i f=0 := by
  obtain ⟨j,hj,eq⟩ := e
  have le := (List.pairwise_cons.mp h).1 j hj
  omega

end PvsNP.CNF.Affine
