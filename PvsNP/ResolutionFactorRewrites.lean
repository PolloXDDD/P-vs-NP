import PvsNP.ResolutionEqualityPaths

/-! A finite combinatorial plan for sorting and collapsing factor
lists by adjacent rewrites. This accounts for the number of local
changes independently of the proof of each change on named gates. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

/-- True selects XOR cancellation; false selects AND idempotence. -/
inductive FactorMove (parity : Bool) : List Nat → List Nat → Prop
  | exchange (pre post : List Nat) (a b : Nat) :
    FactorMove parity (pre++[a,b]++post) (pre++[b,a]++post)
  | cancel (pre post : List Nat) (a : Nat) (h : parity=true) :
    FactorMove parity (pre++[a,a]++post) (pre++post)
  | duplicate (pre post : List Nat) (a : Nat) (h : parity=false) :
    FactorMove parity (pre++[a,a]++post) (pre++[a]++post)

inductive FactorTrace (parity : Bool) : Nat → List Nat → List Nat → Prop
  | refl (xs : List Nat) : FactorTrace parity 0 xs xs
  | step {n : Nat} {xs ys zs : List Nat} :
    FactorMove parity xs ys → FactorTrace parity n ys zs → FactorTrace parity (n+1) xs zs

theorem move_prepend {p : Bool} {xs ys : List Nat} (h : FactorMove p xs ys) (a : Nat) :
    FactorMove p (a::xs) (a::ys) := by
  cases h with
  | exchange pre post x y => exact FactorMove.exchange (a::pre) post x y
  | cancel pre post x h => exact FactorMove.cancel (a::pre) post x h
  | duplicate pre post x h => exact FactorMove.duplicate (a::pre) post x h

theorem trace_prepend {p : Bool} {n : Nat} {xs ys : List Nat} (h : FactorTrace p n xs ys) (a : Nat) :
    FactorTrace p n (a::xs) (a::ys) := by
  induction h with
  | refl xs => exact FactorTrace.refl _
  | step move rest ih => exact FactorTrace.step (move_prepend move a) ih

theorem trace_append {p : Bool} {m n : Nat} {xs ys zs : List Nat}
    (h : FactorTrace p m xs ys) (q : FactorTrace p n ys zs) :
    FactorTrace p (m+n) xs zs := by
  induction h with
  | refl xs => simpa using q
  | @step k xs ys ws move tail ih =>
    have eq : k+1+n=k+n+1 := by omega
    rw [eq]
    exact FactorTrace.step move (ih q)

def insertFactor (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertFactor x ys

def sortFactors : List Nat → List Nat
  | [] => []
  | x::xs => insertFactor x (sortFactors xs)

theorem insert_length (a : Nat) (xs : List Nat) :
    (insertFactor a xs).length=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : a≤x <;> simp [insertFactor,e,ih]

theorem sort_length (xs : List Nat) : (sortFactors xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sortFactors,insert_length,ih]

theorem insert_mem (a b : Nat) (xs : List Nat) :
    b∈insertFactor a xs ↔ b=a ∨ b∈xs := by
  induction xs with
  | nil => simp [insertFactor]
  | cons x xs ih =>
    by_cases e : a≤x
    · simp [insertFactor,e]
    · simp [insertFactor,e,ih,or_left_comm]

theorem insert_ordered {a : Nat} {xs : List Nat}
    (h : xs.Pairwise (·≤·)) : (insertFactor a xs).Pairwise (·≤·) := by
  induction xs with
  | nil => simp [insertFactor]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases e : a≤x
    · simp only [insertFactor,ite_eq_left e,List.pairwise_cons]
      exact ⟨fun b hb => by
        rcases List.mem_cons.mp hb with rfl|hm
        · exact e
        · exact Nat.le_trans e (head b hm),⟨head,tail⟩⟩
    · simp only [insertFactor,ite_eq_right e,List.pairwise_cons]
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases (insert_mem a b xs).mp hb with rfl|hm
      · omega
      · exact head b hm

theorem sort_ordered (xs : List Nat) : (sortFactors xs).Pairwise (·≤·) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insert_ordered ih

theorem insert_trace (p : Bool) (a : Nat) (xs : List Nat) :
    ∃ k,k≤xs.length ∧ FactorTrace p k (a::xs) (insertFactor a xs) := by
  induction xs with
  | nil => exact ⟨0,by simp,FactorTrace.refl _⟩
  | cons x xs ih =>
    by_cases e : a≤x
    · exact ⟨0,by simp,by simpa [insertFactor,e] using FactorTrace.refl (parity := p) (a::x::xs)⟩
    · obtain ⟨k,le,rest⟩ := ih
      refine ⟨k+1,by simp; omega,?_⟩
      rw [insertFactor,ite_eq_right e]
      exact FactorTrace.step (FactorMove.exchange [] xs a x) (trace_prepend rest x)

theorem sort_trace (p : Bool) (xs : List Nat) :
    ∃ k,k≤xs.length^2 ∧ FactorTrace p k xs (sortFactors xs) := by
  induction xs with
  | nil => exact ⟨0,by simp,FactorTrace.refl _⟩
  | cons a xs ih =>
    obtain ⟨m,mb,first⟩ := ih
    obtain ⟨n,nb,second⟩ := insert_trace p a (sortFactors xs)
    refine ⟨m+n,?_,trace_append (trace_prepend first a) second⟩
    rw [sort_length] at nb
    simp only [List.length_cons,Nat.pow_two] at mb ⊢
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

def collapseFactors (p : Bool) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x::y::xs =>
    if x=y then
      if p then collapseFactors p xs else collapseFactors p (y::xs)
    else x::collapseFactors p (y::xs)

theorem collapse_trace (p : Bool) (xs : List Nat) :
    ∃ k,k≤xs.length ∧ FactorTrace p k xs (collapseFactors p xs) := by
  induction xs using collapseFactors.induct p with
  | case1 => exact ⟨0,by simp,FactorTrace.refl _⟩
  | case2 x => exact ⟨0,by simp,FactorTrace.refl _⟩
  | case3 x xs h ih =>
    obtain ⟨k,le,rest⟩ := ih
    refine ⟨k+1,by simp; omega,?_⟩
    simpa [collapseFactors,h] using FactorTrace.step (FactorMove.cancel [] xs x h) rest
  | case4 x xs h ih =>
    obtain ⟨k,le,rest⟩ := ih
    have e : p=false := by cases p <;> simp_all
    refine ⟨k+1,by simp; omega,?_⟩
    simpa [collapseFactors,e] using FactorTrace.step (FactorMove.duplicate [] xs x e) rest
  | case5 x y xs ne ih =>
    obtain ⟨k,le,rest⟩ := ih
    exact ⟨k,by simp at *; omega,by simpa [collapseFactors,ne] using trace_prepend rest x⟩

def normalizeFactors (p : Bool) (xs : List Nat) : List Nat :=
  collapseFactors p (sortFactors xs)

theorem normalize_factor_trace (p : Bool) (xs : List Nat) :
    ∃ k,k≤xs.length^2+xs.length ∧ FactorTrace p k xs (normalizeFactors p xs) := by
  obtain ⟨m,mb,first⟩ := sort_trace p xs
  obtain ⟨n,nb,second⟩ := collapse_trace p (sortFactors xs)
  rw [sort_length] at nb
  exact ⟨m+n,by omega,trace_append first second⟩

theorem collapse_subset (p : Bool) (xs : List Nat) :
    ∀ a∈collapseFactors p xs,a∈xs := by
  induction xs using collapseFactors.induct p with
  | case1 => simp [collapseFactors]
  | case2 x => simp [collapseFactors]
  | case3 x xs h ih =>
    subst p
    intro a ha
    simp [collapseFactors] at ha
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih a ha))
  | case4 x xs h ih =>
    have e : p=false := by cases p <;> simp_all
    subst p
    intro a ha
    simp [collapseFactors] at ha
    exact List.mem_cons_of_mem _ (ih a ha)
  | case5 x y xs ne ih =>
    intro a ha
    simp [collapseFactors,ne] at ha
    rcases ha with rfl|hm
    · simp
    · simp [ih a hm]

theorem collapse_strict (p : Bool) (xs : List Nat) (ordered : xs.Pairwise (·≤·)) :
    (collapseFactors p xs).Pairwise (·<·) := by
  induction xs using collapseFactors.induct p with
  | case1 => simp [collapseFactors]
  | case2 x => simp [collapseFactors]
  | case3 x xs h ih =>
    have rest := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).2
    simpa [collapseFactors,h] using ih rest
  | case4 x xs h ih =>
    have e : p=false := by cases p <;> simp_all
    simpa [collapseFactors,e] using ih (List.pairwise_cons.mp ordered).2
  | case5 x y xs ne ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    rw [collapseFactors,ite_eq_right ne,List.pairwise_cons]
    refine ⟨?_,ih tail⟩
    intro a ha
    have mem := collapse_subset p (y::xs) a ha
    have xy := head y (by simp)
    have lt : x<y := by omega
    rcases List.mem_cons.mp mem with rfl|hm
    · exact lt
    · exact Nat.lt_of_lt_of_le lt ((List.pairwise_cons.mp tail).1 a hm)

theorem normalize_strict (p : Bool) (xs : List Nat) :
    (normalizeFactors p xs).Pairwise (·<·) := collapse_strict p _ (sort_ordered xs)

def factorOp (parity : Bool) : Bool→Bool→Bool := if parity then Bool.xor else (· && ·)

def evaluateFactors (p : Bool) (a : Nat→Bool) (z : Bool) (xs : List Nat) : Bool :=
  xs.foldl (fun b i => factorOp p b (a i)) z

theorem factor_exchange (p z a b : Bool) :
    factorOp p (factorOp p z a) b=factorOp p (factorOp p z b) a := by
  cases p <;> cases z <;> cases a <;> cases b <;> rfl

theorem factor_cancel (z a : Bool) :
    factorOp true (factorOp true z a) a=z := by cases z <;> cases a <;> rfl

theorem factor_duplicate (z a : Bool) :
    factorOp false (factorOp false z a) a=factorOp false z a := by cases z <;> cases a <;> rfl

theorem factor_move_semantics {p : Bool} {xs ys : List Nat} (h : FactorMove p xs ys)
    (a : Nat→Bool) (z : Bool) : evaluateFactors p a z xs=evaluateFactors p a z ys := by
  cases h with
  | exchange pre post x y =>
    simp only [evaluateFactors,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [factor_exchange]
  | cancel pre post x h =>
    subst p
    simp only [evaluateFactors,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [factor_cancel]
  | duplicate pre post x h =>
    subst p
    simp only [evaluateFactors,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [factor_duplicate]

theorem factor_trace_semantics {p : Bool} {k : Nat} {xs ys : List Nat}
    (h : FactorTrace p k xs ys) (a : Nat→Bool) (z : Bool) :
    evaluateFactors p a z xs=evaluateFactors p a z ys := by
  induction h with
  | refl xs => rfl
  | step move rest ih => exact (factor_move_semantics move a z).trans ih

theorem normalize_semantics (p : Bool) (a : Nat→Bool) (z : Bool) (xs : List Nat) :
    evaluateFactors p a z xs=evaluateFactors p a z (normalizeFactors p xs) := by
  obtain ⟨k,_,h⟩ := normalize_factor_trace p xs
  exact factor_trace_semantics h a z

end PvsNP.CNF.ResolutionProof
