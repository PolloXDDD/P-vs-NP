import PvsNP.CNF

/-!
Every accepting input is in the canonical unary-return CNF representation.
The proof reconstructs a literal from the forward and backward walks of
the actual certificate head, including both delimiters.
-/
set_option autoImplicit false
namespace PvsNP.CNF

theorem back_accept_shape (w xs : Bits) (sat : Bool) (n : Nat)
    (len : n ≤ w.length)
    (yes : scan w (.back sat) ((n : Int)-1) xs = true) :
    ∃ rest : Bits, xs = List.replicate n true ++ false :: rest ∧
      scan w (.boundary (afterLiteral sat)) 0 rest = true := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [scan,finish] at yes
    | cons a xs =>
      cases a with
      | false =>
        refine ⟨xs,rfl,?_⟩
        simpa [scan,command,load,Move.apply] using yes
      | true => simp [scan,command,load] at yes
  | succ n ih =>
    cases xs with
    | nil => simp [scan,finish] at yes
    | cons a xs =>
      have lt : n < w.length := by omega
      have eq : ((n+1 : Nat) : Int)-1 = (n : Int) := by omega
      have rd : load w (n : Int) = some w[n] := by rw [load_nat,List.getElem?_eq_getElem lt]
      rw [eq] at yes
      cases a with
      | false => simp [scan,command,rd] at yes
      | true =>
        have step : scan w (.back sat) ((n : Int)-1) xs = true := by
          simpa [scan,command,rd,Move.apply] using yes
        obtain ⟨rest,hr,hy⟩ := ih xs (by omega) step
        exact ⟨rest,by simp only [List.replicate_succ,List.cons_append,hr],hy⟩

theorem index_accept_shape (w xs : Bits) (sat sign : Bool) (i : Nat)
    (yes : scan w (.index sat sign) i xs = true) :
    ∃ (n : Nat) (b : Bool) (rest : Bits),
      xs = List.replicate n true ++ [false] ++ List.replicate (i+n) true ++ [false] ++ rest ∧
      w[i+n]? = some b ∧
      scan w (.boundary (afterLiteral (sat || (b == sign)))) 0 rest = true := by
  induction xs generalizing i with
  | nil => simp [scan,finish] at yes
  | cons a xs ih =>
    cases a with
    | true =>
      have step : scan w (.index sat sign) (↑(i+1 : Nat)) xs = true := by
        simpa [scan,command,Move.apply] using yes
      obtain ⟨n,b,rest,eq,rd,hy⟩ := ih (i+1) step
      refine ⟨n+1,b,rest,?_,?_,hy⟩
      · rw [eq,List.replicate_succ]
        simp only [List.cons_append, List.cons.injEq, true_and]
        rw [show i+(n+1) = i+1+n by omega]
      · rwa [show i+(n+1) = i+1+n by omega]
    | false =>
      cases rd : w[i]? with
      | none => simp [scan,command,load_nat,rd] at yes
      | some b =>
        have lt : i < w.length := by
          by_cases h : i < w.length
          · exact h
          · rw [List.getElem?_eq_none (by omega)] at rd
            contradiction
        have step : scan w (.back (sat || (b == sign))) ((i : Int)-1) xs = true := by
          simpa [scan,command,load_nat,rd,Move.apply] using yes
        obtain ⟨rest,eq,hy⟩ := back_accept_shape w xs _ i (by omega) step
        exact ⟨0,b,rest,by simp [eq],by simpa using rd,hy⟩

/-- Following any accepting literal prefix yields one ordinary literal
    and returns the certificate head to zero. -/
theorem literal_accept_shape (w xs : Bits) (s : Status)
    (yes : scan w (.boundary s) 0 (true :: xs) = true) :
    ∃ (l : Literal) (b : Bool) (rest : Bits),
      true :: xs = litCode l ++ rest ∧ w[l.index]? = some b ∧
      scan w (.boundary (afterLiteral (satisfied s || (b == l.positive)))) 0 rest = true := by
  cases xs with
  | nil => simp [scan,command,finish] at yes
  | cons sign xs =>
    have step : scan w (.index (satisfied s) sign) (0 : Int) xs = true := by
      simpa [scan,command,Move.apply] using yes
    obtain ⟨n,b,rest,eq,rd,hy⟩ := index_accept_shape w xs (satisfied s) sign 0 step
    refine ⟨⟨n,sign⟩,b,rest,?_,?_,hy⟩
    · simp [litCode,eq,List.append_assoc]
    · simpa using rd

/-- At a boundary the remaining accepted input is either the end of a
    formula, or the remaining literals of the current clause followed
    by its terminator and zero or more full clauses. -/
theorem boundary_accept_shape (w xs : Bits) (s : Status)
    (yes : scan w (.boundary s) 0 xs = true) :
    (s = .fresh ∧ xs = []) ∨
    ∃ (c : Clause) (f : Formula), xs = clauseCode c ++ formulaCode f := by
  cases xs with
  | nil =>
    left
    cases s <;> simp_all [scan,finish]
  | cons a xs =>
    cases a with
    | false =>
      have hs : satisfied s = true := by
        cases hs : satisfied s
        · simp [scan,command,hs] at yes
        · rfl
      have next : scan w (.boundary .fresh) 0 xs = true := by
        simpa [scan,command,hs,Move.apply] using yes
      have smaller : xs.length < (false::xs).length := by simp
      rcases boundary_accept_shape w xs .fresh next with ⟨_,rfl⟩ | ⟨c,f,eq⟩
      · exact Or.inr ⟨[],[],rfl⟩
      · exact Or.inr ⟨[],c::f,by simp [eq,clauseCode,formulaCode]⟩
    | true =>
      obtain ⟨l,b,rest,eq,_,hy⟩ := literal_accept_shape w xs s yes
      have smaller : rest.length < (true::xs).length := by
        have h := congrArg List.length eq
        simp only [List.length_cons,List.length_append,literal_length] at h
        simp only [List.length_cons]
        omega
      rcases boundary_accept_shape w rest (afterLiteral (satisfied s || (b == l.positive))) hy with ⟨bad,_⟩ | ⟨c,f,heq⟩
      · cases h : satisfied s || (b == l.positive) <;> simp [afterLiteral,h] at bad
      · exact Or.inr ⟨l::c,f,by rw [eq,heq]; simp [clauseCode,List.append_assoc]⟩
termination_by xs.length
decreasing_by all_goals simp_all <;> omega

theorem accepted_is_canonical (w x : Bits)
    (yes : scan w (.boundary .fresh) 0 x = true) :
    ∃ f : Formula, x = formulaCode f := by
  rcases boundary_accept_shape w x .fresh yes with ⟨_,rfl⟩ | ⟨c,f,h⟩
  · exact ⟨[],rfl⟩
  · exact ⟨c::f,h⟩

/-- The NP language defined by the scanner is exactly the set of encodings
    of satisfiable formulas, including its behavior on malformed inputs. -/
theorem language_exact (x : Bits) :
    LanguageOfCNF x ↔ ∃ f : Formula, x = formulaCode f ∧ Satisfiable f := by
  constructor
  · intro h
    have hh := h
    obtain ⟨w,_,yes⟩ := h
    obtain ⟨f,eq⟩ := accepted_is_canonical w x yes
    exact ⟨f,eq,(language_iff_sat f).mp (eq ▸ hh)⟩
  · rintro ⟨f,rfl,yes⟩
    exact (language_iff_sat f).mpr yes

end PvsNP.CNF
