import PvsNP.UnarySum

/-! Fuse two terms which differ in only one unary factor. No division
or unit pivot is required: absorb both coefficients into the two
new branch weights. Each successful fusion removes one term. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial (Congruent congr_add congr_mul)

def poolWeight (p : Int) (x : Nat) (t u : Term) : Weight :=
  ⟨x,(t.2*atWeight p x false t.1+u.2*atWeight p x false u.1)%p,
     (t.2*atWeight p x true t.1+u.2*atWeight p x true u.1)%p⟩

def poolAt (p : Int) (x : Nat) (t u : Term) : Term :=
  (clean (insert p (poolWeight p x t u) (without x t.1)),1)

theorem pool_weight_value (p : Int) (x : Nat) (t u : Term) (a : Assignment) :
    Congruent p ((poolWeight p x t u).value a)
      (t.2*atWeight p x (a x) t.1+u.2*atWeight p x (a x) u.1) := by
  unfold Weight.value Weight.atBit poolWeight
  cases a x <;> exact Int.emod_emod _ _

theorem pool_at_value (p : Int) (x : Nat) (t u : Term)
    (h : without x t.1=without x u.1) (a : Assignment) :
    Congruent p (termValue (poolAt p x t u) a) (termValue t a+termValue u a) := by
  simp only [poolAt,termValue,Int.one_mul,clean_value]
  have v := (insert_value p (poolWeight p x t u) (without x t.1) a).trans
    (congr_mul (pool_weight_value p x t u a)
      (show Congruent p (product (without x t.1) a) (product (without x t.1) a) from rfl))
  have e := congr_add
    (congr_mul (show Congruent p t.2 t.2 from rfl) (at_weight_original p x t.1 a))
    (congr_mul (show Congruent p u.2 u.2 from rfl) (at_weight_original p x u.1 a))
  rw [←h,←Int.mul_assoc,←Int.mul_assoc,←Int.add_mul] at e
  exact v.trans e

/-- On sorted, unique indices, any difference confined to a single
variable must occur at the first differing index. The subsequent
explicit equality check makes the optimization sound even on
noncanonical inputs. -/
def firstDiff : Key → Key → Option Nat
  | [],[] => none
  | w::_,[] => some w.index
  | [],u::_ => some u.index
  | w::ws,u::us =>
    if w=u then firstDiff ws us else some (min w.index u.index)

def candidates (t u : Term) : List Nat := (firstDiff t.1 u.1).toList

def tryPair (p : Int) (t u : Term) : Option Term :=
  match (candidates t u).find? (fun x => without x t.1==without x u.1) with
  | none => none
  | some x => some (poolAt p x t u)

theorem try_pair_value {p : Int} {t u v : Term} (h : tryPair p t u=some v)
    (a : Assignment) : Congruent p (termValue v a) (termValue t a+termValue u a) := by
  unfold tryPair at h
  cases e : (candidates t u).find? (fun x => without x t.1==without x u.1) with
  | none => rw [e] at h; contradiction
  | some x =>
    rw [e] at h
    have e' := Option.some.inj h
    subst v
    have matched := List.find?_some e
    exact pool_at_value p x t u (by simpa using matched) a

/-- Find one partner for the head, keeping all unmatched terms. -/
def pull (p : Int) (t : Term) : Sum → Option (Term × Sum)
  | [] => none
  | u::us =>
    match tryPair p t u with
    | some v => some (v,us)
    | none =>
      match pull p t us with
      | none => none
      | some (v,tail) => some (v,u::tail)

theorem pull_value {p : Int} {t v : Term} {s rest : Sum}
    (h : pull p t s=some (v,rest)) (a : Assignment) :
    Congruent p (termValue v a+value rest a) (termValue t a+value s a) := by
  induction s generalizing v rest with
  | nil => contradiction
  | cons u us ih =>
    unfold pull at h
    cases e : tryPair p t u with
    | some z =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have c := congr_add (try_pair_value e a) (show Congruent p (value us a) (value us a) from rfl)
      have eq : termValue t a+termValue u a+value us a=termValue t a+(termValue u a+value us a) := by omega
      rw [eq] at c
      exact c
    | none =>
      cases e' : pull p t us with
      | none => simp [e,e'] at h
      | some z =>
        obtain ⟨z,tail⟩ := z
        simp only [e,e',Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have c := congr_add (show Congruent p (termValue u a) (termValue u a) from rfl) (ih e')
        have eq1 : termValue u a+(termValue z a+value tail a)=termValue z a+(termValue u a+value tail a) := by omega
        have eq2 : termValue u a+(termValue t a+value us a)=termValue t a+(termValue u a+value us a) := by omega
        rw [eq1,eq2] at c
        exact c

theorem pull_length {p : Int} {t v : Term} {s rest : Sum}
    (h : pull p t s=some (v,rest)) : rest.length+1=s.length := by
  induction s generalizing v rest with
  | nil => contradiction
  | cons u us ih =>
    unfold pull at h
    cases e : tryPair p t u with
    | some z =>
      simp only [e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | none =>
      cases e' : pull p t us with
      | none => simp [e,e'] at h
      | some z =>
        obtain ⟨z,tail⟩ := z
        simp only [e,e',Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        have eq := ih e'
        simp only [List.length_cons]
        omega

def mergeOnce (p : Int) : Sum → Option Sum
  | [] => none
  | t::ts =>
    match pull p t ts with
    | some (v,rest) => some (v::rest)
    | none => (mergeOnce p ts).map (t::·)

theorem merge_once_value {p : Int} {s out : Sum} (h : mergeOnce p s=some out)
    (a : Assignment) : Congruent p (value out a) (value s a) := by
  induction s generalizing out with
  | nil => contradiction
  | cons t ts ih =>
    unfold mergeOnce at h
    cases e : pull p t ts with
    | some z =>
      obtain ⟨v,rest⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      exact pull_value e a
    | none =>
      cases e' : mergeOnce p ts with
      | none => simp [e,e'] at h
      | some tail =>
        simp only [e,e',Option.map_some,Option.some.injEq] at h
        subst out
        exact congr_add (show Congruent p (termValue t a) (termValue t a) from rfl) (ih e')

theorem merge_once_length {p : Int} {s out : Sum} (h : mergeOnce p s=some out) :
    out.length+1=s.length := by
  induction s generalizing out with
  | nil => contradiction
  | cons t ts ih =>
    unfold mergeOnce at h
    cases e : pull p t ts with
    | some z =>
      obtain ⟨v,rest⟩ := z
      simp only [e,Option.some.injEq] at h
      subst out
      have eq := pull_length e
      simp only [List.length_cons]
      omega
    | none =>
      cases e' : mergeOnce p ts with
      | none => simp [e,e'] at h
      | some tail =>
        simp only [e,e',Option.map_some,Option.some.injEq] at h
        subst out
        have eq := ih e'
        simp only [List.length_cons]
        omega

def compressLoop (p : Int) : Nat → Sum → Sum
  | 0,s => s
  | fuel+1,s =>
    match mergeOnce p s with
    | none => s
    | some t => compressLoop p fuel (compact p t)

theorem compress_loop_value (p : Int) (fuel : Nat) (s : Sum) (a : Assignment) :
    Congruent p (value (compressLoop p fuel s) a) (value s a) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold compressLoop
    split
    next => rfl
    next t eq =>
      exact (ih _).trans ((compact_value p t a).trans (merge_once_value eq a))

theorem compress_loop_length (p : Int) (fuel : Nat) (s : Sum) :
    (compressLoop p fuel s).length≤s.length := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    unfold compressLoop
    split
    next => exact Nat.le_refl _
    next t eq =>
      have h := merge_once_length eq
      have v := Nat.le_trans (ih (compact p t)) (compact_length p t)
      omega

def compress (p : Int) (s : Sum) : Sum := compressLoop p s.length (compact p s)

theorem compress_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (compress p s) a) (value s a) :=
  (compress_loop_value p s.length (compact p s) a).trans (compact_value p s a)

theorem compress_length (p : Int) (s : Sum) : (compress p s).length≤s.length :=
  Nat.le_trans (compress_loop_length p s.length _) (compact_length p s)

/-- Length fuel suffices to reach a local fixed point: each successful
pair fusion reduces the list length. -/
theorem compress_loop_fixed (p : Int) (fuel : Nat) (s : Sum) (h : s.length≤fuel) :
    mergeOnce p (compressLoop p fuel s)=none := by
  induction fuel generalizing s with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp (by omega)
    subst s
    rfl
  | succ fuel ih =>
    unfold compressLoop
    split
    next eq => exact eq
    next t eq =>
      have le := compact_length p t
      have lt := merge_once_length eq
      exact ih _ (by omega)

theorem compress_fixed (p : Int) (s : Sum) : mergeOnce p (compress p s)=none :=
  compress_loop_fixed p s.length _ (compact_length p s)

def add (p : Int) (s t : Sum) : Sum := compress p (s++t)

theorem add_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (add p s t) a) (value s a+value t a) := by
  rw [←value_append]
  exact compress_value p _ a

def mul (p : Int) (s t : Sum) : Sum := compress p (rawMul p s t)

theorem mul_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (mul p s t) a) (value s a*value t a) :=
  (compress_value p _ a).trans (raw_mul_value p s t a)

def restrict (p : Int) (x : Nat) (b : Bool) (s : Sum) : Sum :=
  compress p (s.map (restrictTerm p x b))

theorem restrict_value (p : Int) (x : Nat) (b : Bool) (s : Sum) (a : Assignment) :
    Congruent p (value (restrict p x b s) a) (value s (VariableElimination.override a x b)) :=
  (compress_value p _ a).trans (restrict_raw_value p x b s a)

end PvsNP.CNF.UnaryWeight
