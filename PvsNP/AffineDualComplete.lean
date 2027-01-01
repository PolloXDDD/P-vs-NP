import PvsNP.AffineDualExtract

/-! Automatic scope extraction is exact on the entire canonical
bounded-width parity-CNF class, including contradictory repeated
scopes and zero-variable equations. No external list of equations
has to be supplied to the certificate generator. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth.ParityCert
open ParityProjection (value parity)
open Affine (Row Model row read dot)

theorem erase_nodup {xs : List Nat} (h : xs.Nodup) : xs.eraseDups=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons]
    have keep : xs.filter (fun b => !b==x)=xs := by
      apply List.filter_eq_self.mpr
      intro b hb
      have ne : b≠x := fun e => no (e ▸ hb)
      simp [ne]
    rw [keep,ih nd]

theorem range_sorted (m : Nat) :
    (List.range m).Pairwise (fun a b => (decide (a≤b))=true) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    have lt := List.mem_range.mp ha
    have eq : b=m := by simpa using hb
    simp [eq,show a≤m by omega]

theorem canonical_scope_sorted (m : Nat) (r : Claim) :
    (scope m r).mergeSort=scope m r := by
  apply List.mergeSort_of_pairwise
  exact (range_sorted m).filter _

theorem forbid_indices (is : List Nat) (w : Bits) (len : w.length=is.length) :
    (Affine.forbid is w).map Literal.index=is := by
  induction is generalizing w with
  | nil => cases w <;> simp_all [Affine.forbid]
  | cons i is ih =>
    cases w with
    | nil => simp at len
    | cons b bs => simp [Affine.forbid,ih bs (by simpa using len)]

theorem block_scope {m : Nat} {r : Claim} {c : Clause}
    (h : c∈Affine.parityCNF (scope m r) r.2) :
    Affine.scope c=scope m r := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  have len := ParityProjection.word_length (List.mem_filter.mp hw).1
  unfold Affine.scope InterfaceTable.clauseScope
  rw [forbid_indices _ _ len,erase_nodup (show (scope m r).Nodup from List.nodup_range.filter _),canonical_scope_sorted]

theorem row_scope (m : Nat) (r : Claim) : row m (scope m r) r.2=row m r.1 r.2 := by
  unfold row
  congr 1
  apply List.map_congr_left
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp [scope,hi]

theorem block_group {m : Nat} {rs : List Claim} {r : Claim} (hr : r∈rs) :
    ∀ c∈Affine.parityCNF (scope m r) r.2,
      c∈Affine.group (scope m r) (formula m rs) := by
  intro c hc
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,hr,hc⟩,by simp [block_scope hc]⟩

theorem block_implies {m : Nat} {rs : List Claim} {r : Claim} (hr : r∈rs) :
    Affine.impliesRow m (scope m r) (Affine.group (scope m r) (formula m rs)) r.2=true := by
  apply List.all_eq_true.mpr
  intro w _
  let a := InterfaceTable.decode (scope m r) w
  change (!Affine.test _ a || (dot (row m (scope m r) r.2).1 (Affine.read m a)==r.2))=true
  cases eq : Affine.test (Affine.group (scope m r) (formula m rs)) a
  · simp
  · have model := (Affine.test_exact _ _).mp eq
    have h := (Affine.parity_cnf_exact _ _ a).mp (fun c hc => model c (block_group hr c hc))
    have eval : dot (row m (scope m r) r.2).1 (Affine.read m a)=r.2 := by
      rw [row_scope]
      simpa [row,Affine.read,dot_filter,scope] using h
    simp [eval]

/-- Every original blocking clause is covered by an extracted
equation that imposes its semantics. Even two contradictory parity
equations on the same scope yield two valid implications. -/
theorem extracted_formula_model {cap m : Nat} {rs : List Claim} {a : Nat → Bool}
    (capOK : ∀ r∈rs, (scope m r).length≤cap)
    (h : Model (Affine.extract cap m (formula m rs)) (Affine.read m a)) :
    Residual.satisfies a (formula m rs) := by
  intro c hc
  obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hc
  have hs : scope m r∈Affine.scopes (formula m rs) := by
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨c,hc,block_scope hm⟩
  have rowmem : row m (scope m r) r.2∈Affine.extract cap m (formula m rs) := by
    apply List.mem_flatMap.mpr
    refine ⟨_,hs,?_⟩
    simp only [Affine.extractGroup,capOK r hr,ite_true,List.mem_map]
    exact ⟨r.2,List.mem_filter.mpr ⟨by cases r.2 <;> simp,block_implies hr⟩,rfl⟩
  have eval := h _ rowmem
  rw [Affine.Holds,row_scope] at eval
  have eq : parity ((scope m r).map a)=r.2 := by
    simpa [row,Affine.read,scope,dot_filter] using eval
  exact (Affine.parity_cnf_exact _ _ _).mpr eq c hm

theorem automatic_complete {cap m : Nat} {rs : List Claim}
    (capOK : ∀ r∈rs, (scope m r).length≤cap) :
    (∃ out,generateDerived cap m (formula m rs)=some out) ↔ ¬ Satisfiable (formula m rs) := by
  constructor
  · rintro ⟨out,h⟩
    exact generated_sound h
  · intro no
    apply generated_iff_extract.mpr
    cases e : Affine.solve m (Affine.extract cap m (formula m rs)) with
    | none => rfl
    | some a =>
      obtain ⟨len,model⟩ := Affine.solve_sound (Affine.extract_bounded cap m _) e
      have h : Model (Affine.extract cap m (formula m rs)) (Affine.read m (value a)) := by
        simpa [Affine.read_roundtrip m a len] using model
      exact False.elim (no ⟨value a,extracted_formula_model capOK h⟩)

end PvsNP.CNF.ResolutionWidth.ParityCert
