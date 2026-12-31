import PvsNP.ResidueRankLower

/-! Unit-diagonal triangular minors have full separated rank even
over composite moduli. Unlike a field elimination proof, row
combination uniqueness uses only the unit diagonal and modular
addition/subtraction. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube.ResidueRank
open BooleanPolynomial (Congruent congr_add congr_sub congr_mul)

def LowerZero (p d : Nat) (m : Nat → Nat → Int) : Prop :=
  (∀ i<d,Congruent (p:Int) (m i i) 1) ∧
  (∀ i<d,∀ j<i,Congruent (p:Int) (m i j) 0)

theorem cancel_common {p a b c : Int} (h : Congruent p (a+b) (a+c)) :
    Congruent p b c := by
  have e := congr_sub h (show Congruent p a a from rfl)
  have l : a+b-a=b := by omega
  have r : a+c-a=c := by omega
  rwa [l,r] at e

theorem mix_head_mod {p d : Nat} {m : Nat → Nat → Int} (h : LowerZero p (d+1) m)
    {c : Nat} {cs : List Nat} (len : cs.length=d) :
    Congruent (p:Int) (mix (c::cs) (fun i => m i 0)) c := by
  have t := mix_congr cs (f := fun i => m (i+1) 0) (g := fun _ => 0)
    (fun i hi => h.2 (i+1) (by omega) 0 (by omega))
  have e := congr_add (congr_mul (show Congruent (p:Int) (c:Int) c from rfl)
    (h.1 0 (by omega))) t
  rw [mix_zero,Int.mul_one,Int.add_zero] at e
  exact e

theorem triangular_mix_injective {p d : Nat} (_hp : 1<p) {m : Nat → Nat → Int}
    (h : LowerZero p d m) {u v : List Nat}
    (hu : u∈words p d) (hv : v∈words p d)
    (eq : ∀ j<d,Congruent (p:Int) (mix u (fun i => m i j)) (mix v (fun i => m i j))) :
    u=v := by
  induction d generalizing m u v with
  | zero =>
    have a := (words_spec.mp hu).1
    have b := (words_spec.mp hv).1
    simp_all
  | succ d ih =>
    obtain ⟨lu,bu⟩ := words_spec.mp hu
    obtain ⟨lv,bv⟩ := words_spec.mp hv
    cases u with
    | nil => simp at lu
    | cons c cs =>
      cases v with
      | nil => simp at lv
      | cons e es =>
        have lc : cs.length=d := by simpa using lu
        have le : es.length=d := by simpa using lv
        have a := mix_head_mod h (c := c) lc
        have b := mix_head_mod h (c := e) le
        have z := a.symm.trans ((eq 0 (by omega)).trans b)
        unfold Congruent at z
        have hc := bu c (by simp)
        have he := bv e (by simp)
        rw [Int.emod_eq_of_lt (by omega) (by omega : (c:Int)<p),
          Int.emod_eq_of_lt (by omega) (by omega : (e:Int)<p)] at z
        have ce : c=e := Int.natCast_inj.mp z
        subst e
        have tailLower : LowerZero p d (fun i j => m (i+1) (j+1)) :=
          ⟨fun i hi => h.1 (i+1) (by omega),
           fun i hi j hj => h.2 (i+1) (by omega) (j+1) (by omega)⟩
        have tailEq : ∀ j<d,Congruent (p:Int) (mix cs (fun i => m (i+1) (j+1)))
            (mix es (fun i => m (i+1) (j+1))) := by
          intro j hj
          have z := eq (j+1) (by omega)
          change Congruent (p:Int) ((c:Int)*m 0 (j+1)+mix cs (fun i => m (i+1) (j+1)))
            ((c:Int)*m 0 (j+1)+mix es (fun i => m (i+1) (j+1))) at z
          exact cancel_common z
        have hc' : cs∈words p d := words_spec.mpr ⟨lc,fun i hi => bu i (by simp [hi])⟩
        have he' : es∈words p d := words_spec.mpr ⟨le,fun i hi => bv i (by simp [hi])⟩
        exact congrArg (c::·) (ih tailLower hc' he' tailEq)

theorem triangular_code_inj {p d : Nat} (hp : 1<p) {ts : List Term}
    (h : LowerZero p d (matrix ts)) {u v : List Nat}
    (hu : u∈words p d) (hv : v∈words p d)
    (eq : code p u ts=code p v ts) : u=v := by
  apply triangular_mix_injective hp h hu hv
  intro j hj
  rw [mix_matrix,mix_matrix]
  exact code_combine (by omega) eq j

theorem triangular_rank_lower {p d : Nat} (hp : 1<p) {ts : List Term}
    (h : LowerZero p d (matrix ts)) : d≤ts.length := by
  let codes := (words p d).map (fun w => code p w ts)
  have nd : codes.Nodup := by
    unfold codes
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (words_nodup p d).imp_of_mem (fun hu hv ne eq => ne (triangular_code_inj hp h hu hv eq))
  have sub : codes ⊆ words p ts.length := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact code_mem (by omega) u ts
  have bound := nd.length_le_of_subset sub
  simp [codes,words_length] at bound
  apply Classical.byContradiction
  intro no
  have lt := Nat.pow_lt_pow_right hp (by omega : ts.length<d)
  omega

def transpose (ts : List Term) : List Term := ts.map fun t => ⟨t.right,t.left⟩

theorem transpose_matrix (ts : List Term) (i j : Nat) :
    matrix (transpose ts) i j=matrix ts j i := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.right i*t.left j+matrix (transpose ts) i j=_
    rw [ih,matrix,Int.mul_comm (t.right i)]

theorem upper_triangular_rank_lower {p d : Nat} (hp : 1<p) {ts : List Term}
    (diag : ∀ i<d,Congruent (p:Int) (matrix ts i i) 1)
    (upper : ∀ j<d,∀ i<j,Congruent (p:Int) (matrix ts i j) 0) :
    d≤ts.length := by
  have h : LowerZero p d (matrix (transpose ts)) := by
    constructor
    · intro i hi; rw [transpose_matrix]; exact diag i hi
    · intro i hi j hj; rw [transpose_matrix]; exact upper i hi j hj
  simpa [transpose] using triangular_rank_lower hp h

end PvsNP.CNF.RankCube.ResidueRank
