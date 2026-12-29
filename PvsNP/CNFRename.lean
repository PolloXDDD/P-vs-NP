import PvsNP.CNF

/-!
Renumber variables before expanding unary indices. The size bound depends
on literal occurrences, not on the numeric magnitude of the variable names.
-/
set_option autoImplicit false
namespace PvsNP.CNF

def renameLit (r : Nat → Nat) (l : Literal) : Literal :=
  ⟨r l.index,l.positive⟩

def rename (r : Nat → Nat) (f : Formula) : Formula :=
  f.map (List.map (renameLit r))

def names (f : Formula) : List Nat := f.flatten.map Literal.index

def dense (f : Formula) : Formula := rename (fun i => (names f).idxOf i) f

theorem names_mem {f : Formula} {c : Clause} {l : Literal}
    (hc : c ∈ f) (hl : l ∈ c) : l.index ∈ names f := by
  exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,rfl⟩

theorem flatten_rename (r : Nat → Nat) (f : Formula) :
    (rename r f).flatten = f.flatten.map (renameLit r) := by
  induction f <;> simp [rename, *]

@[simp] theorem rename_count (r : Nat → Nat) (f : Formula) :
    literalCount (rename r f) = literalCount f := by
  simp only [literalCount,flatten_rename,List.length_map]

@[simp] theorem rename_clauses (r : Nat → Nat) (f : Formula) :
    (rename r f).length = f.length := by simp [rename]

/-- A renaming never creates a false positive: a model of the renamed
    formula pulls back along the variable map. -/
theorem rename_sound (r : Nat → Nat) (f : Formula) :
    Satisfiable (rename r f) → Satisfiable f := by
  rintro ⟨a,ha⟩
  refine ⟨fun i => a (r i),fun c hc => ?_⟩
  have h : c.map (renameLit r) ∈ rename r f := List.mem_map.mpr ⟨c,hc,rfl⟩
  obtain ⟨l,hl,yes⟩ := ha _ h
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hl
  exact ⟨orig,ho,yes⟩

/-- Renamings with a left inverse on the used names preserve models in
    the other direction. No injectivity outside that finite set is needed. -/
theorem rename_complete (r back : Nat → Nat) (f : Formula)
    (inv : ∀ i ∈ names f, back (r i) = i) :
    Satisfiable f → Satisfiable (rename r f) := by
  rintro ⟨a,ha⟩
  refine ⟨fun i => a (back i),fun c hc => ?_⟩
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,hl,yes⟩ := ha orig ho
  refine ⟨renameLit r l,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  change a (back (r l.index)) = l.positive
  rw [inv _ (names_mem ho hl)]
  exact yes

theorem name_index_lt {f : Formula} {i : Nat} (h : i ∈ names f) :
    (names f).idxOf i < literalCount f := by
  have hlt := List.idxOf_lt_length_iff.mpr h
  simpa only [names,literalCount,List.length_map] using hlt

theorem name_index_inverse {f : Formula} {i : Nat} (h : i ∈ names f) :
    (names f)[(names f).idxOf i]?.getD 0 = i := by
  have lt := List.idxOf_lt_length_iff.mpr h
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem dense_iff_sat (f : Formula) : Satisfiable (dense f) ↔ Satisfiable f :=
  ⟨rename_sound _ _,rename_complete _ (fun i => (names f)[i]?.getD 0) _
    (fun _ h => name_index_inverse h)⟩

theorem dense_index_lt {f : Formula} {l : Literal} (h : l ∈ (dense f).flatten) :
    l.index < literalCount f := by
  rw [dense,flatten_rename] at h
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp h
  exact name_index_lt (List.mem_map.mpr ⟨orig,ho,rfl⟩)

@[simp] theorem dense_count (f : Formula) : literalCount (dense f) = literalCount f :=
  rename_count _ _

@[simp] theorem dense_clauses (f : Formula) : (dense f).length = f.length :=
  rename_clauses _ _

/-- Executable formula-level map to the verifier's bit-language. -/
def denseCode (f : Formula) : Bits := formulaCode (dense f)

theorem denseCode_correct (f : Formula) :
    LanguageOfCNF (denseCode f) ↔ Satisfiable f :=
  (language_iff_sat _).trans (dense_iff_sat _)

theorem denseCode_size (f : Formula) :
    (denseCode f).length ≤ (2*literalCount f+4)*literalCount f+f.length := by
  unfold denseCode
  simpa using formula_length_le (dense f) (literalCount f)
    (fun l h => Nat.le_of_lt (dense_index_lt h))

/-- Completeness with a certificate of exactly L bits, rather than one
    whose length follows the expanded unary encoding. -/
theorem dense_witness {f : Formula} (h : Satisfiable f) :
    ∃ w : Bits, w.length = literalCount f ∧ check w (dense f) = true := by
  obtain ⟨a,ha⟩ := (dense_iff_sat f).mpr h
  let n := literalCount f
  let w : Bits := List.ofFn (fun i : Fin n => a i.val)
  have len : w.length = n := by simp [w]
  have lt (c : Clause) (hc : c ∈ dense f) (l : Literal) (hl : l ∈ c) :
      l.index < n := dense_index_lt (List.mem_flatten.mpr ⟨c,hc,hl⟩)
  refine ⟨w,len,List.all_eq_true.mpr (fun c hc => ?_)⟩
  apply (clauseOK_spec w false c).mpr
  refine ⟨fun l hl => by rw [len]; exact lt c hc l hl,Or.inr ?_⟩
  obtain ⟨l,hl,yes⟩ := ha c hc
  refine ⟨l,hl,?_⟩
  rw [List.getElem?_eq_getElem (by rw [len]; exact lt c hc l hl)]
  simp [w,yes]

theorem dense_verifier_iff (f : Formula) :
    Satisfiable f ↔ ∃ w : Bits, w.length = literalCount f ∧
      verifier.eval (denseCode f) w ((denseCode f).length+1) = some true := by
  constructor
  · intro h
    obtain ⟨w,len,yes⟩ := dense_witness h
    exact ⟨w,len,by rw [denseCode,eval_formula,yes]⟩
  · rintro ⟨w,_,yes⟩
    rw [denseCode,eval_formula] at yes
    exact (dense_iff_sat f).mp (check_sound (Option.some.inj yes))

/-- The transform makes the dependency on original variable magnitude
    disappear from the certificate length and the actual verification cost. -/
theorem dense_bounded_iff (f : Formula) :
    Satisfiable f ↔ ∃ w : Bits, w.length = literalCount f ∧
      verifier.eval (denseCode f) w
        ((2*literalCount f+4)*literalCount f+f.length+1) = some true := by
  constructor
  · intro h
    obtain ⟨w,len,yes⟩ := (dense_verifier_iff f).mp h
    exact ⟨w,len,verifier.run_mono _ _ (Nat.add_le_add_right (denseCode_size f) 1) _ _ yes⟩
  · rintro ⟨w,_,yes⟩
    have orig := eval_formula w (dense f)
    have run := verifier.run_mono (denseCode f) w
      (Nat.add_le_add_right (denseCode_size f) 1) _ _ orig
    exact (dense_iff_sat f).mp (check_sound (Option.some.inj (run.symm.trans yes)))

private def sparse : Formula :=
  [[⟨1000000000000000000000000000000000000000000000,true⟩,⟨81,false⟩],
    [⟨81,true⟩],[⟨1000000000000000000000000000000000000000000000,true⟩]]

#guard dense sparse == [[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩],[⟨0,true⟩]]
#guard (denseCode sparse).length == 23
#guard verifier.eval (denseCode sparse) [true,true,false,false] 24 == some true
#guard verifier.eval (denseCode sparse) [true,false,false,false] 24 == some false

end PvsNP.CNF
