import PvsNP.AffineBounds

/-! An independent algebraic contradiction certificate and a verified
CNF encoding of parity constraints. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words parity)
open VariableElimination (holds)
open Residual (satisfies)

def sumRows : System → Row
  | [] => ([],false)
  | r::rs => addRow r (sumRows rs)

theorem sum_rows_holds {rs : System} {a : Bits} (h : Model rs a) :
    Holds (sumRows rs) a := by
  induction rs with
  | nil => cases a <;> rfl
  | cons r rs ih =>
    exact (add_row_holds (h r (by simp))).mpr (ih (fun s hs => h s (by simp [hs])))

theorem zero_dot (cs a : Bits) (h : cs.all (fun b => !b)=true) :
    dot cs a=false := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    have e : c=false ∧ cs.all (fun b => !b)=true := by simpa using h
    cases a with
    | nil => rfl
    | cons b bs => simp [dot,e.1,ih bs e.2]

def contradiction (rs : System) : Bool :=
  let r := sumRows rs
  r.1.all (fun b => !b) && r.2

theorem contradiction_sound {rs : System} (h : contradiction rs=true) :
    ∀ a,¬ Model rs a := by
  intro a m
  have both := Bool.and_eq_true_iff.mp h
  have z := zero_dot _ a both.1
  have eq := sum_rows_holds m
  unfold Holds at eq
  rw [z,both.2] at eq
  contradiction

/-- Block exactly a given word on the listed variables. -/
def forbid : List Nat → Bits → Clause
  | i::is,b::bs => ⟨i,!b⟩::forbid is bs
  | _,_ => []

theorem forbid_exact (is : List Nat) (w : Bits) (a : Nat → Bool)
    (len : w.length=is.length) : holds a (forbid is w) ↔ is.map a≠w := by
  induction is generalizing w with
  | nil =>
    have e := List.length_eq_zero_iff.mp len
    subst w
    simp [forbid,holds]
  | cons i is ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      have e : bs.length=is.length := by simpa using len
      change (∃ l∈⟨i,!b⟩::forbid is bs,a l.index=l.positive) ↔ a i::is.map a≠b::bs
      simp only [List.mem_cons]
      constructor
      · rintro ⟨l,h,eq⟩
        intro same
        rcases h with rfl | h
        · have head := (List.cons.inj same).1
          cases ai : a i <;> cases b <;> simp_all
        · exact (ih bs e).mp ⟨l,h,eq⟩ (List.cons.inj same).2
      · intro h
        by_cases head : a i=b
        · have tail : is.map a≠bs := fun t => h (by rw [head,t])
          obtain ⟨l,hl,yes⟩ := (ih bs e).mpr tail
          exact ⟨l,.inr hl,yes⟩
        · have flip : a i= !b := by cases ai : a i <;> cases b <;> simp_all
          exact ⟨⟨i,!b⟩,.inl rfl,flip⟩

def parityCNF (is : List Nat) (rhs : Bool) : Formula :=
  ((words is.length).filter fun w => parity w != rhs).map (forbid is)

theorem parity_cnf_exact (is : List Nat) (rhs : Bool) (a : Nat → Bool) :
    satisfies a (parityCNF is rhs) ↔ parity (is.map a)=rhs := by
  constructor
  · intro m
    apply Classical.byContradiction
    intro ne
    have hw : is.map a∈words is.length := by simpa using InterfaceTable.mem_words (is.map a)
    have mem : forbid is (is.map a)∈parityCNF is rhs :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hw,by simpa using ne⟩,rfl⟩
    exact (forbid_exact is (is.map a) a (by simp)).mp (m _ mem) rfl
  · intro h c hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    obtain ⟨mem,bad⟩ := List.mem_filter.mp hw
    apply (forbid_exact is w a (ParityProjection.word_length mem)).mpr
    intro eq
    subst w
    simp [h] at bad

theorem parity_cnf_count (is : List Nat) (rhs : Bool) :
    (parityCNF is rhs).length≤2^is.length := by
  unfold parityCNF
  rw [List.length_map,←ParityProjection.words_length]
  exact List.length_filter_le _ _

end PvsNP.CNF.Affine
