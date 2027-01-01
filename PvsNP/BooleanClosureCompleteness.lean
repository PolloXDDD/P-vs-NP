import PvsNP.BooleanClosureCorrect

/-! Every numbered capped polynomial-calculus derivation lies in
the computed fixed-point row space. In particular, if the preceding
checker accepts a capped certificate, the new decision procedure
finds its constant-one consequence without being given that proof. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure

def Included (n d : Nat) (ps rows : List Poly) : Prop :=
  ∀ p∈rows, degreeOK n d p=true ∧ InSpan n d ps p

theorem next_included {n d : Nat} {f : Formula} {ps rows : List Poly} {s : Step} {p : Poly}
    (h : BasisOK n d ps) (fixed : round n d ps=ps)
    (init : ∀ q∈initial n d f,InSpan n d ps q)
    (prior : Included n d ps rows) (e : next n d f rows s=some p) :
    degreeOK n d p=true ∧ InSpan n d ps p := by
  unfold next at e
  cases r : raw n d f rows s with
  | none => simp [r] at e
  | some q =>
    rw [r] at e
    change (if degreeOK n d (reduce q) then some (reduce q) else none)=some p at e
    split at e
    next cap =>
      have eq := Option.some.inj e
      subst p
      refine ⟨cap,?_⟩
      cases s with
      | input i =>
        simp only [raw] at r
        cases a : f[i]? with
        | none => simp [a] at r
        | some c =>
          rw [a] at r
          change (if (InterfaceTable.clauseScope c).length≤d then some (clauseFalse n c) else none)=some q at r
          split at r
          next guard =>
            have eq := Option.some.inj r
            subst q
            apply init
            apply List.mem_map.mpr
            exact ⟨c,List.mem_filter.mpr ⟨List.mem_of_getElem? a,decide_eq_true guard⟩,rfl⟩
          next => contradiction
      | add i j =>
        simp only [raw] at r
        cases a : rows[i]? with
        | none => simp [a] at r
        | some x =>
          cases b : rows[j]? with
          | none => simp [a,b] at r
          | some y =>
            simp [a,b] at r
            subst q
            obtain ⟨cx,mx⟩ := prior x (List.mem_of_getElem? a)
            obtain ⟨cy,my⟩ := prior y (List.mem_of_getElem? b)
            exact span_add_poly (degreeOK_fits cx) (degreeOK_fits cy) mx my
      | multiply i l =>
        simp only [raw] at r
        cases a : rows[i]? with
        | none => simp [a] at r
        | some x =>
          rw [a] at r
          change (if l.index<n then some (mul x (literalFalse n l)) else none)=some q at r
          split at r
          next guard =>
            have eq := Option.some.inj r
            subst q
            obtain ⟨cx,mx⟩ := prior x (List.mem_of_getElem? a)
            exact fixed_multiply h fixed guard cx mx cap
          next => contradiction
    next => contradiction

theorem replay_included {n d : Nat} {f : Formula} {ps rows out : List Poly} {ss : List Step}
    (h : BasisOK n d ps) (fixed : round n d ps=ps)
    (init : ∀ q∈initial n d f,InSpan n d ps q)
    (prior : Included n d ps rows) (e : replay n d f ss rows=some out) :
    Included n d ps out := by
  induction ss generalizing rows with
  | nil => simp [replay] at e; subst out; exact prior
  | cons s ss ih =>
    simp only [replay] at e
    cases r : next n d f rows s with
    | none => simp [r] at e
    | some p =>
      have run : replay n d f ss (rows++[p])=some out := by simpa [r] using e
      apply ih ?_ run
      intro q hq
      rcases List.mem_append.mp hq with old|new
      · exact prior q old
      · have eq : q=p := by simpa using new
        subst q
        exact next_included h fixed init prior r

theorem detect_of_verify {n d : Nat} {f : Formula} {ss : List Step}
    (h : Calculus.verify n d f ss=true) : detect n d f=true := by
  obtain ⟨check,ok⟩ := Bool.and_eq_true_iff.mp h
  have bd := (Refutation.bounded_check_iff n f).mp check
  have fin := final_spec (d := d) bd
  cases e : replay n d f ss [] with
  | none => simp [e] at ok
  | some out =>
    rw [e] at ok
    have mem := List.contains_iff_mem.mp ok
    have inc := replay_included fin.1 fin.2.1 fin.2.2 (by simp [Included]) e (constant n 1) mem
    exact Bool.and_eq_true_iff.mpr ⟨check,(member_exact (vectors_width n d (finalBasis n d f))
      (Degree.coefficient_length (Degree.basis n d) (constant n 1))).mpr inc.2⟩

/-- For opposing implication paths, the automatic fixed-point
procedure is complete at degree three by the earlier certificate theorem. -/
theorem detect_of_opposing_paths {n : Nat} {f : Formula} {init : List Step}
    {rows : List Poly} {x y z : Literal} {i j : Nat} {p q : Poly}
    {left right : List (Nat × Literal)}
    (bd : Refutation.boundedCheck n f=true)
    (run : replay n 3 f init []=some rows)
    (hx : x.index<n) (hy : y.index<n) (hz : z.index<n)
    (hi : rows[i]?=some p) (hj : rows[j]?=some q)
    (hp : Represents n p (implication x y)) (hq : Represents n q (implication (opposite x) z))
    (L : Path n rows y left (opposite x)) (R : Path n rows z right x) :
    detect n 3 f=true := by
  obtain ⟨ss,_,checked⟩ := opposing_paths_certificate bd run hx hy hz hi hj hp hq L R
  exact detect_of_verify checked

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
