import PvsNP.SignedGroupResidueOps
import PvsNP.InterfaceCNF

/-! Explicit finite sum-product tables over integer residues. Scope
controls the represented function; scalar entries need not be Boolean.
The evaluator multiplies and adds with a reduction at every operation. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open InterfaceTable (AgreeOn decode decode_map map_agree mem_words clauseScope clauseTest clauseTest_congr)
open ParityProjection (words words_length)
open VariableElimination (override)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open BooleanPolynomial (Congruent congr_add congr_mul residueProduct residueProduct_exact)

abbrev Assignment := Nat → Bool

structure Factor where
  scope : List Nat
  rows : List (Bits × Int)
  clause : Option Clause := none
  deriving Repr

def Factor.value (t : Factor) (a : Assignment) : Int :=
  match t.clause with
  | none => (t.rows.lookup (t.scope.map a)).getD 0
  | some c => indicator (clauseTest c (InterfaceTable.decode t.scope (t.scope.map a)))

theorem factor_congr {t : Factor} {a b : Assignment} (h : AgreeOn t.scope a b) :
    t.value a=t.value b := by simp [Factor.value,map_agree h]

def tabulate (s : List Nat) (f : Assignment → Int) : Factor :=
  ⟨s,(words s.length).map (fun w => (w,f (InterfaceTable.decode s w))),none⟩

theorem lookup_tabulate {xs : List Bits} {w : Bits} (h : w∈xs) (f : Bits → Int) :
    (xs.map fun u => (u,f u)).lookup w=some (f w) := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    by_cases e : w=u
    · subst u; simp
    · have ht : w∈us := by simpa [e] using h
      have ne : (w == u)=false := by simpa using e
      simp [List.lookup_cons,ne,ih ht]

theorem tabulate_exact (s : List Nat) (f : Assignment → Int)
    (locality : ∀ a b, AgreeOn s a b → f a=f b) (a : Assignment) :
    (tabulate s f).value a=f a := by
  have h : s.map a∈words s.length := by simpa using mem_words (s.map a)
  simp only [tabulate,Factor.value]
  rw [lookup_tabulate h]
  exact locality _ _ (decode_map s a)

theorem tabulate_size (s : List Nat) (f : Assignment → Int) :
    (tabulate s f).rows.length=2^s.length := by simp [tabulate,words_length]

def scopes (fs : List Factor) : List Nat := (fs.flatMap Factor.scope).eraseDups

theorem mem_scopes {fs : List Factor} {i : Nat} :
    i∈scopes fs ↔ ∃ t∈fs,i∈t.scope := by simp [scopes]

def product (fs : List Factor) (a : Assignment) : Int :=
  (fs.map fun t => t.value a).prod

def modProduct (p : Int) (fs : List Factor) (a : Assignment) : Int :=
  residueProduct p (fs.map fun t => t.value a)

theorem mod_product_exact (p : Int) (fs : List Factor) (a : Assignment) :
    modProduct p fs a=product fs a%p := residueProduct_exact _ _

theorem product_congr {fs : List Factor} {a b : Assignment}
    (h : AgreeOn (scopes fs) a b) : product fs a=product fs b := by
  unfold product
  congr 1
  apply List.map_congr_left
  intro t ht
  exact factor_congr (fun i hi => h i (mem_scopes.mpr ⟨t,ht,hi⟩))

def bucket (x : Nat) (fs : List Factor) : List Factor := fs.filter fun t => t.scope.contains x
def outside (x : Nat) (fs : List Factor) : List Factor := fs.filter fun t => !t.scope.contains x
def boundary (x : Nat) (fs : List Factor) : List Nat := (scopes fs).filter (· != x)

theorem split_product (x : Nat) (fs : List Factor) (a : Assignment) :
    product fs a=product (bucket x fs) a*product (outside x fs) a := by
  induction fs with
  | nil => rfl
  | cons t ts ih =>
    cases e : t.scope.contains x
    · simp only [product,bucket,outside,List.filter_cons,e,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.prod_cons] at *
      rw [ih]
      ac_rfl
    · simp only [product,bucket,outside,List.filter_cons,e,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.prod_cons] at *
      rw [ih]
      ac_rfl

theorem outside_unchanged (x : Nat) (fs : List Factor) (a : Assignment) (v : Bool) :
    product (outside x fs) (override a x v)=product (outside x fs) a := by
  apply product_congr
  intro i hi
  obtain ⟨t,ht,hi⟩ := mem_scopes.mp hi
  have no : x∉t.scope := by simpa [outside] using (List.mem_filter.mp ht).2
  have ne : i≠x := fun eq => no (eq ▸ hi)
  simp [override,ne]

theorem extend_agree {x : Nat} {fs : List Factor} {a b : Assignment}
    (h : AgreeOn (boundary x fs) a b) (v : Bool) :
    AgreeOn (scopes fs) (override a x v) (override b x v) := by
  intro i hi
  by_cases eq : i=x
  · simp [override,eq]
  · simp [override,eq,h i (List.mem_filter.mpr ⟨hi,by simp [eq]⟩)]

def project (p : Int) (x : Nat) (fs : List Factor) : Factor :=
  tabulate (boundary x fs) fun a =>
    (modProduct p fs (override a x false)+modProduct p fs (override a x true))%p

theorem project_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    (project p x fs).value a=
      (product fs (override a x false)+product fs (override a x true))%p := by
  unfold project
  rw [tabulate_exact]
  · rw [mod_product_exact,mod_product_exact,←Int.add_emod]
  · intro a b h
    simp only [mod_product_exact]
    rw [product_congr (extend_agree h false),product_congr (extend_agree h true)]

def step (p : Int) (x : Nat) (fs : List Factor) : List Factor :=
  project p x (bucket x fs)::outside x fs

theorem step_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (step p x fs) a)
      (product fs (override a x false)+product fs (override a x true)) := by
  change Congruent p ((project p x (bucket x fs)).value a*product (outside x fs) a) _
  rw [project_exact,split_product x fs (override a x false),
    split_product x fs (override a x true),outside_unchanged,outside_unchanged,
    ←Int.add_mul]
  apply congr_mul _ (show Congruent p (product (outside x fs) a) (product (outside x fs) a) from rfl)
  apply Int.emod_emod

theorem project_size (p : Int) (x : Nat) (fs : List Factor) :
    (project p x fs).rows.length=2^(boundary x fs).length := tabulate_size .. 

theorem project_scope (p : Int) (x : Nat) (fs : List Factor) :
    (project p x fs).scope=boundary x fs := rfl

theorem step_scope {p : Int} {x i : Nat} {fs : List Factor}
    (h : i∈scopes (step p x fs)) : i∈scopes fs ∧ i≠x := by
  obtain ⟨t,ht,hi⟩ := mem_scopes.mp h
  rcases List.mem_cons.mp ht with eq | ho
  · subst t
    rw [project_scope] at hi
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hi
    obtain ⟨u,hu,hi⟩ := mem_scopes.mp h1
    exact ⟨mem_scopes.mpr ⟨u,(List.mem_filter.mp hu).1,hi⟩,by simpa using h2⟩
  · have no : x∉t.scope := by simpa [outside] using (List.mem_filter.mp ho).2
    exact ⟨mem_scopes.mpr ⟨t,(List.mem_filter.mp ho).1,hi⟩,fun eq => no (eq ▸ hi)⟩

def eliminate (p : Int) : List Nat → List Factor → List Factor
  | [],fs => fs
  | x::xs,fs => eliminate p xs (step p x fs)

end PvsNP.CNF.ResidueTable
