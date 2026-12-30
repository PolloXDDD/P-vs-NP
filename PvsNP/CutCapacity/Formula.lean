import PvsNP.CutCapacity.Clause

/-!
Record all short clause tokens by a single presence mask. Long
tokens are self-delimiting and pay for their own headers out of
the unary input length. This counts possible signatures only.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF

def catalog (k : Nat) (f : Formula) :=
  (Prefix.words (26*k)).map fun v => decide (v ∈ f.map (token k))

def long (k : Nat) (f : Formula) :=
  f.filter fun c => decide (26*k < (token k c).length)

def signature (k : Nat) (f : Formula) : Bits :=
  catalog k f ++ (long k f).flatMap (token k)

theorem token_ne (k : Nat) (c : Clause) (xs : Bits) : token k c ++ xs ≠ [] := by
  simp [token,Cumulative.header]

theorem stream_read {k : Nat} (hk : 0 < k) {f g : Formula}
    (eq : f.flatMap (token k) = g.flatMap (token k)) :
    f.map (token k) = g.map (token k) := by
  induction f generalizing g with
  | nil =>
    cases g with
    | nil => rfl
    | cons c g => exact False.elim (token_ne k c _ eq.symm)
  | cons c f ih =>
    cases g with
    | nil => exact False.elim (token_ne k c _ eq)
    | cons d g =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      have tail := (token_prefix hk eq).2
      have head := List.append_cancel_right (tail ▸ eq : token k c ++ g.flatMap (token k) =
        token k d ++ g.flatMap (token k))
      rw [List.map_cons,List.map_cons,head,ih tail]

theorem long_mem {k : Nat} {v : Bits} (large : 26*k < v.length) (f : Formula) :
    v ∈ (long k f).map (token k) ↔ v ∈ f.map (token k) := by
  constructor
  · intro h
    exact (List.filter_sublist.map _).subset h
  · intro h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true large⟩,rfl⟩

theorem signature_read {k : Nat} (hk : 0 < k) {f g : Formula}
    (eq : signature k f = signature k g) (v : Bits) :
    v ∈ f.map (token k) ↔ v ∈ g.map (token k) := by
  unfold signature at eq
  have cat := List.append_inj_left eq (by simp [catalog])
  by_cases short : v.length ≤ 26*k
  · have e := List.map_eq_map_iff.mp cat v ((Prefix.mem_words ..).mpr short)
    simpa using e
  · have e : (long k f).flatMap (token k) = (long k g).flatMap (token k) :=
      List.append_cancel_left (by rw [cat] at eq; exact eq)
    rw [←long_mem (Nat.lt_of_not_ge short),stream_read hk e,long_mem (Nat.lt_of_not_ge short)]

theorem clause_agree {c d : Clause} (same : ∀ l, l ∈ c ↔ l ∈ d) (w : Bits) (s : Bool) :
    clauseOK w s c = clauseOK w s d := by
  apply Bool.eq_iff_iff.mpr
  simp only [clauseOK_spec,same]

theorem check_preserved {k : Nat} (hk : 0 < k) {f g : Formula}
    (eq : signature k f = signature k g) (w : Bits) (yes : check w f = true) :
    check w g = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have mem := (signature_read hk eq (token k d)).mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)
  obtain ⟨c,hc,e⟩ := List.mem_map.mp mem
  have same := (token_prefix hk (congrArg (· ++ ([] : Bits)) e)).1
  rw [←clause_agree same]
  exact List.all_eq_true.mp yes c hc

theorem check_agree {k : Nat} (hk : 0 < k) {f g : Formula}
    (eq : signature k f = signature k g) (w : Bits) :
    check w f = check w g :=
  Bool.eq_iff_iff.mpr ⟨check_preserved hk eq w,check_preserved hk eq.symm w⟩

theorem long_cost {k : Nat} (hk : 0 < k) (c : Clause) (large : 26*k < (token k c).length) :
    k * (token k c).length ≤ 6 * (clauseCode c).length := by
  have bound := token_length hk c
  have pay := Nat.mul_le_mul_left k (by omega : (token k c).length ≤ 12*(indices c/k))
  rw [Nat.mul_left_comm k 12] at pay
  have low := Nat.mul_div_le (indices c) k
  rw [clause_length]
  unfold indices at *
  omega

theorem stream_cost {k : Nat} (hk : 0 < k) (f : Formula) :
    k * ((long k f).flatMap (token k)).length ≤ 6 * (formulaCode f).length := by
  unfold long formulaCode
  induction f with
  | nil => simp
  | cons c f ih =>
    rw [List.flatMap_cons,List.length_append,List.filter_cons]
    split
    next h =>
      rw [List.flatMap_cons,List.length_append,Nat.mul_add,Nat.mul_add 6]
      exact Nat.add_le_add (long_cost hk c (of_decide_eq_true h)) ih
    · omega

theorem signature_cost {k : Nat} (hk : 0 < k) (f : Formula) :
    k * (signature k f).length ≤ k * 2^(26*k+1) + 6 * (formulaCode f).length := by
  rw [signature,List.length_append,catalog,List.length_map,Nat.mul_add]
  have len := Prefix.words_length (26*k)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (stream_cost hk f)

end PvsNP.CutCapacity
