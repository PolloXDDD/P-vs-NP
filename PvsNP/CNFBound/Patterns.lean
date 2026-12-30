import PvsNP.Clauses
import PvsNP.Lookup.Family

/-!
A prefix of canonical CNF clauses rules out selected complete assignments.
The query fixes one assignment by unit clauses. This permits a direct
lower bound for the eleven-state verifier's own language.
-/
set_option autoImplicit false
namespace PvsNP.CNFBound
open CNF Clauses CircuitCNF

/-- Bits are indexed from the right, so the tail uses the same indices. -/
def pattern : Bits → Clause
  | [] => []
  | b::bs => ⟨bs.length,b⟩ :: pattern bs

theorem pattern_read (w : Bits) (l : Literal) (h : l ∈ pattern w) :
    l.index < w.length ∧ w.reverse[l.index]? = some l.positive := by
  induction w with
  | nil => simp [pattern] at h
  | cons b bs ih =>
    rw [pattern] at h
    rcases List.mem_cons.mp h with rfl | e
    · simp
    · obtain ⟨lt,read⟩ := ih e
      rw [List.reverse_cons,List.getElem?_append_left (by simpa using lt),read]
      simp [Nat.lt_succ_of_lt lt]

theorem pattern_model (w : Bits) : ∃ a, All a (pattern w) := by
  refine ⟨fun i => w.reverse[i]?.getD false,fun l h => ?_⟩
  simp [Holds,(pattern_read w l h).2]

theorem pattern_unique (a : Assignment) {w v : Bits} (len : w.length = v.length)
    (hw : All a (pattern w)) (hv : All a (pattern v)) : w=v := by
  induction w generalizing v with
  | nil => simpa using len.symm
  | cons b bs ih =>
    cases v with
    | nil => simp at len
    | cons c cs =>
      have h : bs.length = cs.length := Nat.succ.inj len
      have hb : a bs.length = b := hw _ List.mem_cons_self
      have hc : a cs.length = c := hv _ List.mem_cons_self
      rw [h] at hb
      exact congr (congrArg List.cons (hb.symm.trans hc))
        (ih h (fun l hl => hw l (List.mem_cons_of_mem _ hl))
          (fun l hl => hv l (List.mem_cons_of_mem _ hl)))

def exclude (ws : List Bits) : Formula := ws.flatMap fun w => forbid (pattern w)

def pin (v : Bits) : Formula := (pattern v).map fun l => [l]

theorem pin_spec (a : Assignment) (v : Bits) : Model a (pin v) ↔ All a (pattern v) := by
  constructor
  · intro h l hl
    obtain ⟨z,hz,eq⟩ := h [l] (List.mem_map.mpr ⟨l,hl,rfl⟩)
    rw [List.mem_singleton.mp hz] at eq
    exact eq
  · intro h c hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    exact ⟨l,List.mem_singleton_self _,h l hl⟩

theorem exclude_pin (ws : List Bits) (v : Bits) (len : ∀ w ∈ ws, w.length = v.length) :
    Satisfiable (exclude ws ++ pin v) ↔ v ∉ ws := by
  constructor
  · rintro ⟨a,ha⟩ hv
    obtain ⟨hx,hp⟩ := (model_append a _ _).mp ha
    have ban := (model_flatMap _ _ _).mp hx v hv
    exact (forbid_correct a _).mp ban ((pin_spec a v).mp hp)
  · intro no
    obtain ⟨a,ha⟩ := pattern_model v
    refine ⟨a,(model_append a _ _).mpr ⟨(model_flatMap _ _ _).mpr ?_,(pin_spec _ _).mpr ha⟩⟩
    intro w hw
    apply (forbid_correct _ _).mpr
    exact fun h => no ((pattern_unique _ (len w hw) h ha) ▸ hw)

theorem membership (ws : List Bits) (v : Bits) (len : ∀ w ∈ ws, w.length = v.length) :
    LanguageOfCNF (formulaCode (exclude ws) ++ formulaCode (pin v)) ↔ v ∉ ws := by
  have e : formulaCode (exclude ws ++ pin v) =
      formulaCode (exclude ws) ++ formulaCode (pin v) := List.flatMap_append
  rw [← e,language_iff_sat]
  exact exclude_pin ws v len

/-- The same length for every forbidden assignment of a fixed width. -/
def block (n : Nat) : Nat := n*n+3*n+1
def querySize (n : Nat) : Nat := n*n+4*n

theorem forbid_size (w : Bits) : (formulaCode (forbid (pattern w))).length = block w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [pattern,forbid,formulaCode,clauseCode,List.map_cons,
      List.flatMap_cons,List.length_append,literal_length,neg,List.length_cons,block,
      Nat.mul_succ,Nat.succ_mul] at ih ⊢
    omega

theorem query_size (w : Bits) : (formulaCode (pin w)).length = querySize w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [pattern,pin,formulaCode,List.map_cons,List.flatMap_cons,clauseCode,
      List.flatMap_nil,List.length_append,List.length_cons,List.length_nil,
      literal_length,querySize,Nat.mul_succ,Nat.succ_mul] at ih ⊢
    omega

theorem exclude_size (ws : List Bits) (n : Nat) (len : ∀ w ∈ ws, w.length=n) :
    (formulaCode (exclude ws)).length = ws.length * block n := by
  induction ws with
  | nil => simp [formulaCode,exclude]
  | cons w ws ih =>
    have e : formulaCode (exclude (w::ws)) =
        formulaCode (forbid (pattern w)) ++ formulaCode (exclude ws) := List.flatMap_append
    rw [e,List.length_append,forbid_size,len w List.mem_cons_self,
      ih (fun u hu => len u (List.mem_cons_of_mem _ hu)),List.length_cons,Nat.succ_mul,Nat.add_comm]

end PvsNP.CNFBound
