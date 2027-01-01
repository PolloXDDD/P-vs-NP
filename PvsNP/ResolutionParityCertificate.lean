import PvsNP.ResolutionGridBounds
import PvsNP.CutRank.Terminals
import PvsNP.ResolutionCapped

/-! A stronger certificate format for bounded-scope parity equations.
Each claimed equation is justified by the actual ordinary CNF:
every forbidden local assignment must have its blocking clause in the
input. XOR the checked equations; an odd right-hand side and even
occurrence of every variable certify contradiction. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionWidth
open ParityProjection (parity)
open Residual (satisfies)

theorem width_raw (c : Clause) : width c≤c.length := by
  have h := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
    (l₂:=c.map Literal.index) (fun _ hm => List.mem_eraseDups.mp hm)
  simpa [width] using h

theorem capped_fits {cap : Nat} {f t : Formula} {ss : List ResolutionProof.Step}
    (h : ResolutionProof.cappedRun cap f ss=some t) (first : ResolutionProof.FitsWidth cap f) :
    ResolutionProof.FitsWidth cap t := by
  induction ss generalizing f with
  | nil => simp [ResolutionProof.cappedRun] at h; subst t; exact first
  | cons s ss ih =>
    cases e : ResolutionProof.cappedStep cap f s with
    | none => simp [ResolutionProof.cappedRun,e] at h
    | some g =>
      exact ih (by simpa [ResolutionProof.cappedRun,e] using h)
        (ResolutionProof.capped_step_iff.mp e).2

/-- A fixed width cap fails on an explicit bounded-width CNF,
even though an unrestricted ordinary resolution proof exists. -/
theorem square_cap_failure {n cap : Nat} (hn : 2≤n) (hcap : 4*cap<n)
    (ss : List ResolutionProof.Step) :
    ResolutionProof.verifyCapped cap (Square.graph n).formula ss=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
  cases e : ResolutionProof.cappedRun cap (Square.graph n).formula ss with
  | none => simp [e] at rest
  | some t =>
    have empty : []∈t := by simpa [e,List.any_eq_true,List.isEmpty_iff] using rest
    have runok := ResolutionProof.capped_run_original e
    have proof := (ResolutionProof.verify_iff _ _).mpr ⟨t,runok,empty⟩
    obtain ⟨u,c,ok,mem,w⟩ := Square.width_lower hn proof
    rw [runok] at ok
    have eq := Option.some.inj ok
    subst u
    have fit := capped_fits e ((ResolutionProof.width_ok_iff _ _).mp first)
    have b := width_raw c
    have a := fit c mem
    omega

namespace ParityCert
abbrev Claim := List Nat × Bool

def scope (m : Nat) (r : Claim) : List Nat :=
  (List.range m).filter r.1.contains

def checked (m : Nat) (f : Formula) (r : Claim) : Bool :=
  decide ((scope m r).length≤4) && (Affine.parityCNF (scope m r) r.2).all f.contains

def evenColumns (m : Nat) (rs : List Claim) : Bool :=
  (List.range m).all fun i => !(parity (rs.map fun r => r.1.contains i))

def verify (m : Nat) (f : Formula) (rs : List Claim) : Bool :=
  rs.all (checked m f) && evenColumns m rs && parity (rs.map Prod.snd)

theorem checked_equation {m : Nat} {f : Formula} {r : Claim}
    (h : checked m f r=true) {a : Nat → Bool} (ha : satisfies a f) :
    parity ((scope m r).map a)=r.2 := by
  apply (Affine.parity_cnf_exact _ _ _).mp
  intro c hc
  have mem := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) c hc
  exact ha c (List.contains_iff_mem.mp mem)

/-- Sound for arbitrary CNFs, not just graph-generated inputs. -/
theorem sound {m : Nat} {f : Formula} {rs : List Claim}
    (h : verify m f rs=true) : ¬ Satisfiable f := by
  rintro ⟨a,ha⟩
  have both := Bool.and_eq_true_iff.mp h
  obtain ⟨rcheck,even⟩ := Bool.and_eq_true_iff.mp both.1
  have equal : (rs.map fun r => parity ((scope m r).map a))=rs.map Prod.snd := by
    apply List.map_congr_left
    intro r hr
    exact checked_equation (List.all_eq_true.mp rcheck _ hr) ha
  rw [show (rs.map fun r => parity ((scope m r).map a))=
      (rs.map fun r => parity ((List.range m).map fun i => r.1.contains i && a i)) by
    apply List.map_congr_left
    intro r _
    exact parity_filter _ _ _] at equal
  have zero : parity (rs.map fun r => parity ((List.range m).map fun i => r.1.contains i && a i))=false := by
    rw [parity_swap]
    rw [show ((List.range m).map fun i => parity (rs.map fun r => r.1.contains i && a i))=
        ((List.range m).map fun _ => false) by
      apply List.map_congr_left
      intro i hi
      have ev := List.all_eq_true.mp even i hi
      cases ai : a i
      · simp [parity_false]
      · simpa using ev]
    exact parity_false _
  rw [equal,both.2] at zero
  contradiction

def squareClaims (n : Nat) : List Claim :=
  (Square.graph n).vertices.map fun v => ((Square.graph n).incidence v,(Square.graph n).charge v)

def fastSquareClaims (n : Nat) : List Claim :=
  let g := Square.fastGraph n
  g.vertices.map fun v => (g.incidence v,g.charge v)

theorem fast_claims_exact (n : Nat) : fastSquareClaims n=squareClaims n := by
  simp [fastSquareClaims,squareClaims,Square.fast_graph_exact]

theorem square_scope (n v : Nat) :
    scope ((Square.graph n).edges.length)
      ((Square.graph n).incidence v,(Square.graph n).charge v)=(Square.graph n).incidence v := by
  have range : List.range (Square.graph n).edges.length=(Square.graph n).edges := by
    simp [Square.graph]
  rw [scope,range]
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp [incidence_mem,hi,Graph.incident]

theorem square_checked (n : Nat) (v : Nat) (hv : v∈(Square.graph n).vertices) :
    checked ((Square.graph n).edges.length) (Square.graph n).formula
      ((Square.graph n).incidence v,(Square.graph n).charge v)=true := by
  rw [checked,square_scope]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simpa using Square.degree_le n v,?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨v,hv,hc⟩)

/-- A certificate for the explicit grid consists only of its original
bounded-scope parity equations. Their XOR cancels every variable. -/
theorem square_verified {n : Nat} (pos : 0<n) :
    verify ((Square.graph n).edges.length) (Square.graph n).formula (squareClaims n)=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      exact square_checked n v hv
    · apply List.all_eq_true.mpr
      intro i hi
      have mem : i∈(Square.graph n).edges := by simpa [Square.graph] using hi
      have h := edge_even (Square.valid n) i mem (fun _ => true)
      have eq : ((squareClaims n).map fun r => r.1.contains i)=
          ((Square.graph n).vertices.map fun v => (Square.graph n).incident v i && true) := by
        rw [squareClaims,List.map_map]
        apply List.map_congr_left
        intro v _
        apply Bool.eq_iff_iff.mpr
        simp [incidence_mem,mem,Graph.incident]
      rw [eq,h]
      rfl
  · simpa [squareClaims,List.map_map,Function.comp_def] using Square.odd pos

theorem square_claim_count (n : Nat) : (squareClaims n).length=n*n := by
  simp [squareClaims,Square.graph]

theorem square_claim_width {n : Nat} {r : Claim} (h : r∈squareClaims n) :
    r.1.length≤4 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact Square.degree_le n v

/-- A claim accepted by the scope guard requires at most sixteen
ordinary CNF membership checks, independently of the global grid. -/
theorem local_check_count {m : Nat} {r : Claim} (h : (scope m r).length≤4) :
    (Affine.parityCNF (scope m r) r.2).length≤16 := by
  exact Nat.le_trans (Affine.parity_cnf_count _ _) (Nat.pow_le_pow_right (by decide) h)

theorem claim_slots (rs : List Claim) (h : ∀ r∈rs, r.1.length≤4) :
    (rs.map fun r => r.1.length).sum≤4*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have a := h r (by simp)
    have b := ih (fun r hr => h r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem square_claim_slots (n : Nat) :
    ((squareClaims n).map fun r => r.1.length).sum≤4*(n*n) := by
  have h := claim_slots (squareClaims n) (fun _ hr => square_claim_width hr)
  simpa [square_claim_count] using h

end ParityCert
end PvsNP.CNF.ResolutionWidth
