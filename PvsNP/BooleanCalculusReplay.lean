import PvsNP.BooleanCalculusCompose

/-! The local algebraic bound is connected to the actual numbered replay.
Arbitrary-length implication paths can be folded with three new rows
per edge while every derived row stays in degree at most three. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus
open Degree

theorem next_multiply {n d : Nat} {f : Formula} {rows : List Poly}
    {i : Nat} {p : Poly} {l : Literal} (h : rows[i]?=some p) (b : l.index<n)
    (cap : degreeOK n d (product n p l)=true) :
    next n d f rows (.multiply i l)=some (product n p l) := by
  unfold next raw
  simp [h,b,product]; exact cap

theorem next_add {n d : Nat} {f : Formula} {rows : List Poly}
    {i j : Nat} {p q : Poly} (h : rows[i]?=some p) (g : rows[j]?=some q)
    (cap : degreeOK n d (reduce (p++q))=true) :
    next n d f rows (.add i j)=some (reduce (p++q)) := by
  simp [next,raw,h,g,cap]

theorem cap_mono {n d e : Nat} {p : Poly} (h : degreeOK n d p=true) (le : d≤e) :
    degreeOK n e p=true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)
  exact Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true (Nat.le_trans (of_decide_eq_true b) le)⟩

theorem get_append_left {α : Type} {xs ys : List α} {i : Nat} {p : α}
    (h : xs[i]?=some p) : (xs++ys)[i]?=some p := by
  have iLt := List.getElem?_eq_some_iff.mp h
  obtain ⟨lt,_⟩ := iLt
  rw [List.getElem?_append_left lt,h]

theorem replay_compose {n : Nat} {f : Formula} {rows : List Poly} {i j : Nat}
    {p q : Poly} {x y z : Literal}
    (h : rows[i]?=some p) (g : rows[j]?=some q)
    (hx : x.index<n) (hy : y.index<n) (hz : z.index<n)
    (hp : Represents n p (implication x y)) (hq : Represents n q (implication y z)) :
    replay n 3 f (compose i j rows.length x z) rows =
      some (rows++[product n p z,product n q (opposite x),derived n p q x z]) := by
  obtain ⟨c1,c2,c3,_⟩ := composition_caps hx hy hz hp hq
  have ox : (opposite x).index<n := hx
  have first := next_multiply (f := f) h hz c1
  have second := next_multiply (f := f) (get_append_left (ys := [product n p z]) g) ox c2
  let rs := rows++[product n p z,product n q (opposite x)]
  have h1 : rs[rows.length]?=some (product n p z) := by simp [rs]
  have h2 : rs[rows.length+1]?=some (product n q (opposite x)) := by simp [rs]
  have third := next_add (f := f) h1 h2 (cap_mono c3 (by decide : 2≤3))
  simp only [compose,replay,first]
  change (do
    let p2 ← next n 3 f (rows++[product n p z]) (.multiply j (opposite x))
    let p3 ← next n 3 f ((rows++[product n p z])++[p2]) (.add rows.length (rows.length+1))
    some (((rows++[product n p z])++[p2])++[p3]))=_
  rw [second]
  change (do
    let p3 ← next n 3 f ((rows++[product n p z])++[product n q (opposite x)]) (.add rows.length (rows.length+1))
    some (((rows++[product n p z])++[product n q (opposite x)])++[p3]))=_
  rw [show (rows++[product n p z])++[product n q (opposite x)]=rs by simp [rs,List.append_assoc],third]
  simp [rs,derived,List.append_assoc]

/-- Each pair in a path supplies an original or earlier row
for the implication from the previous literal to its target. -/
inductive Path (n : Nat) (rows : List Poly) : Literal → List (Nat × Literal) → Literal → Prop where
  | done (x : Literal) : Path n rows x [] x
  | more (x z y : Literal) (j : Nat) (rest : List (Nat × Literal)) (p : Poly) :
      z.index<n → rows[j]?=some p → Represents n p (implication x z) →
      Path n rows z rest y → Path n rows x ((j,z)::rest) y

theorem path_extend {n : Nat} {rows tail : List Poly} {x z : Literal} {edges : List (Nat × Literal)}
    (h : Path n rows x edges z) : Path n (rows++tail) x edges z := by
  induction h with
  | done x => exact .done x
  | more x z y j rest p h1 h2 h3 h4 ih =>
    exact .more x z y j rest p h1 (get_append_left h2) h3 ih

theorem replay_append (n d : Nat) (f : Formula) (xs ys : List Step) (rows : List Poly) :
    replay n d f (xs++ys) rows = (replay n d f xs rows >>= replay n d f ys) := by
  induction xs generalizing rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,replay]
    cases h : next n d f rows x
    · rfl
    · exact ih _

/-- An arbitrary-length path has an executable degree-three extension
of exactly three new lines per edge. A specific final index remains
available for subsequent composition. -/
theorem path_replay {n : Nat} {f : Formula} {rows : List Poly} {x y z : Literal}
    {edges : List (Nat × Literal)} {i : Nat} {p : Poly}
    (hx : x.index<n) (hy : y.index<n) (hr : rows[i]?=some p)
    (hp : Represents n p (implication x y)) (path : Path n rows y edges z) :
    ∃ (ss : List Step) (out : List Poly) (j : Nat) (q : Poly),
      ss.length=3*edges.length ∧
      replay n 3 f ss rows=some out ∧
      out[j]?=some q ∧ Represents n q (implication x z) := by
  induction edges generalizing rows x y z i p with
  | nil =>
    cases path
    exact ⟨[],rows,i,p,rfl,rfl,hr,hp⟩
  | cons edge edges ih =>
    cases path with
    | more y v z j rest q hv hq rep sub =>
      let ext := [product n p v,product n q (opposite x),derived n p q x v]
      have one := replay_compose (f := f) hr hq hx hy hv hp rep
      have bounded := (composition_caps hx hy hv hp rep).2.2.2
      have last : (rows++ext)[rows.length+2]?=some (derived n p q x v) := by
        simp [ext]
      have continued := path_extend (tail := ext) sub
      obtain ⟨ss,out,jj,qq,len,run,ref,final⟩ := ih hx hv last bounded continued
      refine ⟨compose i j rows.length x v++ss,out,jj,qq,?_,?_,ref,final⟩
      · simp [compose_length,len]; omega
      · rw [replay_append,one]
        exact run

theorem replay_prefix {n d : Nat} {f : Formula} {ss : List Step} {rows out : List Poly}
    (h : replay n d f ss rows=some out) : ∃ suffix,out=rows++suffix := by
  induction ss generalizing rows with
  | nil =>
    simp [replay] at h
    exact ⟨[],by simp [h]⟩
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      have h2 : replay n d f ss (rows++[p])=some out := by simpa [e] using h
      obtain ⟨suffix,eq⟩ := ih h2
      exact ⟨p::suffix,by rw [eq]; simp [List.append_assoc]⟩

theorem degree_constant (n d : Nat) : degreeOK n d (constant n 1)=true := by
  simp [degreeOK,constant,weight_zero]

theorem opposed_sum {n : Nat} {p q : Poly} {x : Literal} (hx : x.index<n)
    (hp : Represents n p (implication x (opposite x)))
    (hq : Represents n q (implication (opposite x) x)) :
    reduce (p++q)=constant n 1 := by
  have ox : (opposite x).index<n := hx
  apply reduced_constant (by
    intro t ht
    exact (List.mem_append.mp ht).elim (hp.1 t) (hq.1 t))
  intro a al
  subst n
  rw [eval_append,odd_add,hp.2 a rfl,hq.2 a rfl,
    eval_clause_false a _ (implication_bound hx ox),
    eval_clause_false a _ (implication_bound ox hx),
    implication_false,implication_false,opposite_truth,eval_constant]
  cases litSat a x <;> rfl

theorem replay_opposed {n : Nat} {f : Formula} {rows : List Poly} {i j : Nat}
    {p q : Poly} {x : Literal} (hx : x.index<n)
    (hi : rows[i]?=some p) (hj : rows[j]?=some q)
    (hp : Represents n p (implication x (opposite x)))
    (hq : Represents n q (implication (opposite x) x)) :
    replay n 3 f [.add i j] rows=some (rows++[constant n 1]) := by
  have eq := opposed_sum hx hp hq
  have cap : degreeOK n 3 (reduce (p++q))=true := by rw [eq]; exact degree_constant n 3
  simp [replay,next_add hi hj cap,eq]

/-- Given a replayed initial prefix containing the first edge of two
opposing paths, extend it by exactly three lines per remaining edge
and one concluding addition. No bound on the number of vertices or
the length of either path is required. -/
theorem opposing_paths_certificate {n : Nat} {f : Formula} {initial : List Step}
    {rows : List Poly} {x y z : Literal} {i j : Nat} {p q : Poly}
    {left right : List (Nat × Literal)}
    (bd : Refutation.boundedCheck n f=true)
    (init : replay n 3 f initial []=some rows)
    (hx : x.index<n) (hy : y.index<n) (hz : z.index<n)
    (hi : rows[i]?=some p) (hj : rows[j]?=some q)
    (hp : Represents n p (implication x y))
    (hq : Represents n q (implication (opposite x) z))
    (L : Path n rows y left (opposite x))
    (R : Path n rows z right x) :
    ∃ ss : List Step, ss.length=initial.length+3*left.length+3*right.length+1 ∧
      verify n 3 f ss=true := by
  obtain ⟨sl,rl,il,pl,lenL,runL,refL,repL⟩ := path_replay (f := f) hx hy hi hp L
  obtain ⟨suffixL,eqL⟩ := replay_prefix runL
  have hj' : rl[j]?=some q := by rw [eqL]; exact get_append_left hj
  have R' : Path n rl z right x := by rw [eqL]; exact path_extend R
  have ox : (opposite x).index<n := hx
  obtain ⟨sr,rr,ir,pr,lenR,runR,refR,repR⟩ := path_replay (f := f) ox hz hj' hq R'
  obtain ⟨suffixR,eqR⟩ := replay_prefix runR
  have refL' : rr[il]?=some pl := by rw [eqR]; exact get_append_left refL
  have endRun := replay_opposed (f := f) hx refL' refR repL repR
  refine ⟨initial++sl++sr++[.add il ir],by simp [lenL,lenR]; omega,?_⟩
  have run : replay n 3 f (initial++sl++sr++[.add il ir]) []=some (rr++[constant n 1]) := by
    rw [replay_append,replay_append,replay_append,init]
    change (replay n 3 f sl rows >>= replay n 3 f sr >>= replay n 3 f [.add il ir])=_
    rw [runL]
    change (replay n 3 f sr rl >>= replay n 3 f [.add il ir])=_
    rw [runR]
    exact endRun
  unfold verify
  rw [bd,run]
  simp

end PvsNP.CNF.BooleanPolynomial.Calculus
