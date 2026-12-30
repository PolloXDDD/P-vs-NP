import PvsNP.CutCapacity.Prefix

/-!
Equal signatures imply equal right languages, with no promise on
the suffix. The choice of a live decomposition is noncomputable.
The resulting map bounds the number of distinguishable prefixes.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF Sparse

theorem closed_scan (w z : Bits) (f : Formula) :
    scan w (.boundary .fresh) 0 (formulaCode f ++ z) =
      if check w f then scan w (.boundary .fresh) 0 z else false := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change scan w _ _ ((clauseCode c ++ formulaCode f) ++ z) = _
    rw [List.append_assoc,scan_clause,ih]
    cases h : clauseOK w false c <;> simp [check,show satisfied .fresh = false by rfl,h]

def valid (w : Bits) (c : Clause) :=
  c.all (fun l => decide (l.index < w.length))

theorem current_scan (w z : Bits) (c : Clause) (s : Status) :
    scan w (.boundary s) 0 (c.flatMap litCode ++ z) =
      if valid w c then scan w (.boundary
        (if c.isEmpty then s else afterLiteral (clauseOK w (satisfied s) c))) 0 z
      else false := by
  induction c generalizing s with
  | nil => rfl
  | cons l c ih =>
    rw [List.flatMap_cons,List.append_assoc,scan_literal]
    cases e : w[l.index]? with
    | none =>
      have out : ¬l.index < w.length := by
        intro h
        rw [List.getElem?_eq_getElem h] at e
        contradiction
      simp [valid,out]
    | some b =>
      have ok : l.index < w.length := by
        apply Nat.lt_of_not_ge
        intro h
        rw [List.getElem?_eq_none h] at e
        contradiction
      dsimp only
      rw [ih,clauseOK,e]
      cases c <;> simp [valid,clauseOK,ok]

theorem current_agree {c d : Clause} (same : ∀ l, l ∈ c ↔ l ∈ d) (w z : Bits) :
    scan w (.boundary .fresh) 0 (c.flatMap litCode ++ z) =
    scan w (.boundary .fresh) 0 (d.flatMap litCode ++ z) := by
  have v : valid w c = valid w d := by
    apply Bool.eq_iff_iff.mpr
    simp only [valid,List.all_eq_true,same]
  have e : c.isEmpty = d.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,same]
  rw [current_scan,current_scan,v,e,clause_agree same]

def Frame.name {n : Nat} (k : Nat) (s : Frame n) : Bits :=
  s.next.positive :: (field (n.log2+1) s.next.index ++
    (field (n.log2+1) s.seen ++ (token k s.current ++ signature k s.done)))

theorem Frame.agree {n k : Nat} (hk : 0 < k) {s t : Frame n}
    (eq : s.name k = t.name k) (w z : Bits) :
    scan w (.boundary .fresh) 0 (s.text ++ z) =
      scan w (.boundary .fresh) 0 (t.text ++ z) := by
  obtain ⟨sign,e⟩ := List.cons.inj eq
  obtain ⟨idx,r⟩ := field_prefix (Nat.lt_of_le_of_lt s.small Nat.lt_log2_self)
    (Nat.lt_of_le_of_lt t.small Nat.lt_log2_self) e
  obtain ⟨len,tail⟩ := field_prefix (Nat.lt_of_le_of_lt s.bound Nat.lt_log2_self)
    (Nat.lt_of_le_of_lt t.bound Nat.lt_log2_self) r
  obtain ⟨openPart,closed⟩ := token_prefix hk tail
  have nxt : s.next = t.next := by
    change Literal.mk s.next.index s.next.positive = t.next
    rw [idx,sign]
  simp only [text,List.append_assoc,closed_scan,nxt,len,check_agree hk closed w,
    current_agree openPart]

open Classical in
noncomputable def name (n k : Nat) (x : Bits) : Bits :=
  if h : x.length ≤ n ∧ Live x then
    true :: (Classical.choose (decompose h.1 h.2)).name k
  else []

def Fresh (x y : Bits) : Prop :=
  ∀ w z : Bits, scan w (.boundary .fresh) 0 (x ++ z) = scan w (.boundary .fresh) 0 (y ++ z)

theorem same_scan {n k : Nat} (hk : 0 < k) {x y : Bits}
    (hx : x.length ≤ n) (hy : y.length ≤ n) (eq : name n k x = name n k y) :
    Fresh x y := by
  intro w z
  classical
  by_cases a : Live x
  · by_cases b : Live y
    · rw [name,name,dite_eq_left ⟨hx,a⟩,dite_eq_left ⟨hy,b⟩] at eq
      have ex := Classical.choose_spec (decompose hx a)
      have ey := Classical.choose_spec (decompose hy b)
      rw [ex,ey,Frame.agree hk (List.cons.inj eq).2]
    · simp [name,hx,hy,a,b] at eq
  · by_cases b : Live y
    · simp [name,hx,hy,a,b] at eq
    · apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => False.elim (a ⟨z,(language_scan _).mpr ⟨w,h⟩⟩),
        fun h => False.elim (b ⟨z,(language_scan _).mpr ⟨w,h⟩⟩)⟩

theorem Fresh.language {x y : Bits} (h : Fresh x y) (z : Bits) :
    LanguageOfCNF (x ++ z) ↔ LanguageOfCNF (y ++ z) := by
  rw [language_scan,language_scan]
  exact exists_congr fun w => by rw [h w z]

theorem same_continuations {n k : Nat} (hk : 0 < k) {x y : Bits}
    (hx : x.length ≤ n) (hy : y.length ≤ n) (eq : name n k x = name n k y) (z : Bits) :
    LanguageOfCNF (x ++ z) ↔ LanguageOfCNF (y ++ z) :=
  (same_scan hk hx hy eq).language z

end PvsNP.CutCapacity
