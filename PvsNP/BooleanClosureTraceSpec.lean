import PvsNP.BooleanClosureExport

/-! Correctness of each proof-export state transition. Algebraic
basis entries retain their original closure ordering; the separately
replayed row may differ in monomial ordering but has the same
bounded-degree coefficient vector. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

def Trace.Valid (n d : Nat) (f : Formula) (t : Trace) : Prop :=
  replay n d f t.steps []=some t.rows ∧ ValidRefs n d t.rows t.entries

def Trace.Extends (t u : Trace) : Prop := ∃ suffix : List Poly,u.rows=t.rows++suffix

theorem Trace.extends_refl (t : Trace) : t.Extends t := ⟨[],by simp⟩

theorem Trace.extends_trans {t u v : Trace} (a : t.Extends u) (b : u.Extends v) : t.Extends v := by
  obtain ⟨x,xe⟩ := a
  obtain ⟨y,ye⟩ := b
  exact ⟨x++y,by rw [ye,xe,List.append_assoc]⟩

theorem Trace.valid_extend_refs {n d : Nat} {t u : Trace} {es : List Entry}
    (e : t.Extends u) (h : ValidRefs n d t.rows es) : ValidRefs n d u.rows es := by
  obtain ⟨suffix,eq⟩ := e
  rw [eq]
  exact refs_extend h

theorem empty_trace_valid (n d : Nat) (f : Formula) : Trace.Valid n d f emptyTrace :=
  ⟨rfl,by simp [emptyTrace,ValidRefs]⟩

theorem trace_polys_cap {n d : Nat} {f : Formula} {t : Trace} (h : t.Valid n d f) :
    ∀ p∈t.polys,degreeOK n d p=true := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact (h.2 e he).choose_spec.2.2.1

theorem coeff_equiv {n d : Nat} {p q : Poly} (hp : Fits n p) (hq : Fits n q)
    (e : Equivalent n p q) : coefficients (basis n d) p=coefficients (basis n d) q := by
  unfold coefficients
  apply List.map_congr_left
  intro s hs
  exact equivalent_coeff hp hq e s (low_len n d s hs)

theorem record_spec {n d : Nat} {f : Formula} {t : Trace} {p q : Poly} {ss : List Step} {i : Nat}
    {out : List Poly} (h : t.Valid n d f) (pc : degreeOK n d p=true) (qc : degreeOK n d q=true)
    (eq : Equivalent n q p) (run : replay n d f ss t.rows=some out) (ref : out[i]?=some q) :
    ∃ u, record n d f t p ss i=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=insert n d t.polys p := by
  have co := coeff_equiv (d := d) (degreeOK_fits qc) (degreeOK_fits pc) eq
  unfold record insert
  by_cases yes : memberPoly n d t p=true
  · exact ⟨t,by simp [yes],h,t.extends_refl,by change t.polys=(if memberPoly n d t p then t.polys else p::t.polys); simp [yes]⟩
  · have no : memberPoly n d t p=false := Bool.eq_false_iff.mpr yes
    let u : Trace := ⟨t.steps++ss,out,(i,p)::t.entries⟩
    have ext : t.Extends u := replay_prefix run
    refine ⟨u,?_,⟨?_,?_⟩,ext,?_⟩
    · simp [no,run,ref,pc,qc,co,u]
    · change replay n d f (t.steps++ss) []=some out
      rw [replay_append,h.1]
      exact run
    · intro e he
      rcases List.mem_cons.mp he with eqe|he
      · subst e
        exact ⟨q,ref,qc,pc,eq⟩
      · exact Trace.valid_extend_refs ext h.2 e he
    · change p::t.polys=(if memberPoly n d t p then t.polys else p::t.polys)
      simp [no]

theorem literal_index {n : Nat} {l : Literal} (h : l∈literals n) : l.index<n := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  simp at hm
  rcases hm with rfl|rfl <;> exact List.mem_range.mp hi

theorem next_input {n d : Nat} {f : Formula} {rows : List Poly} {i : Nat} {c : Clause}
    (ref : f[i]?=some c) (guard : (InterfaceTable.clauseScope c).length≤d)
    (cap : degreeOK n d (reduce (clauseFalse n c))=true) :
    next n d f rows (.input i)=some (reduce (clauseFalse n c)) := by
  simp [next,raw,ref,guard,cap]

theorem input_one {n d : Nat} {f : Formula} {t : Trace} {i : Nat} {c : Clause}
    (bd : BooleanPolynomial.Bounded n f) (h : t.Valid n d f)
    (ref : f[i]?=some c) (guard : (InterfaceTable.clauseScope c).length≤d) :
    ∃ u, record n d f t (reduce (clauseFalse n c)) [.input i] t.rows.length=some u ∧
      u.Valid n d f ∧ t.Extends u ∧ u.polys=insert n d t.polys (reduce (clauseFalse n c)) := by
  let p := reduce (clauseFalse n c)
  have cap := initial_cap (d := d) bd p
    (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_of_getElem? ref,decide_eq_true guard⟩,rfl⟩)
  have next := next_input (rows := t.rows) ref guard cap
  exact record_spec h cap cap (fun _ _ => rfl) (by simp [replay,next,p])
    (by simp : (t.rows++[p])[t.rows.length]?=some p)

def allowed (n d : Nat) (cs : List (Clause × Nat)) : List Poly :=
  (cs.filter fun c => (InterfaceTable.clauseScope c.1).length≤d).map fun c =>
    reduce (clauseFalse n c.1)

theorem input_trace_spec {n d : Nat} {f : Formula} {t : Trace}
    (bd : BooleanPolynomial.Bounded n f) (h : t.Valid n d f)
    (cs : List (Clause × Nat)) (refs : ∀ e∈cs,f[e.2]?=some e.1) :
    ∃ u,inputTrace n d f cs t=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=extend n d t.polys (allowed n d cs) := by
  induction cs generalizing t with
  | nil => exact ⟨t,rfl,h,t.extends_refl,rfl⟩
  | cons e cs ih =>
    by_cases guard : (InterfaceTable.clauseScope e.1).length≤d
    · obtain ⟨v,run,vh,ext,eq⟩ := input_one bd h (refs e (by simp)) guard
      obtain ⟨u,run',uh,ext',eq'⟩ := ih vh (fun e he => refs e (by simp [he]))
      refine ⟨u,?_,uh,Trace.extends_trans ext ext',?_⟩
      · rcases e with ⟨c,i⟩
        simp [inputTrace,guard,run,run']
      · simp [allowed,guard,extend,eq',eq]
    · obtain ⟨u,run,uh,ext,eq⟩ := ih h (fun e he => refs e (by simp [he]))
      refine ⟨u,?_,uh,ext,?_⟩
      · rcases e with ⟨c,i⟩
        simp [inputTrace,guard,run]
      · simp [allowed,guard,eq]

theorem derive_mask_spec {n d : Nat} {f : Formula} {t : Trace} {es : List Entry} {l : Literal}
    (h : t.Valid n d f) (valid : ValidRefs n d t.rows es) (hl : l.index<n) (w : Bits)
    (legal : degreeOK n d (product n (combo w (es.map Prod.snd)) l)=true) :
    ∃ u,deriveMask n d f es l w t=some u ∧ u.Valid n d f ∧ t.Extends u ∧
      u.polys=insert n d t.polys (product n (combo w (es.map Prod.snd)) l) := by
  cases es with
  | nil =>
    have z : product n (combo w ([] : List Poly)) l=[] := by cases w <;> rfl
    have mem : memberPoly n d t []=true :=
      (member_exact (vectors_width n d t.polys) (coefficient_length _ _)).mpr
        (by rw [coeff_nil]; exact span_zero _ _)
    refine ⟨t,by simp [deriveMask,z,record,mem],h,t.extends_refl,?_⟩
    simp only [List.map_nil,z]
    change t.polys=(if memberPoly n d t [] then t.polys else []::t.polys)
    simp [mem]
  | cons e es =>
    obtain ⟨v,ref,cap,_,_⟩ := valid e (by simp)
    obtain ⟨out,q,run,last,qc,eq⟩ := realize_product (f := f) ref cap valid hl w legal
    let ss := (realize t.rows.length e.1 (e::es) w).1
    have len := replay_count run
    have pos : out.length=t.rows.length+ss.length+1 := by simpa [ss,Nat.add_assoc] using len
    have lookup : out[t.rows.length+ss.length]?=some q := by
      rw [show t.rows.length+ss.length=out.length-1 by omega]
      simpa only [List.getLast?_eq_getElem?] using last
    obtain ⟨u,run',uh,ext,eq'⟩ := record_spec h legal qc eq run lookup
    exact ⟨u,by simpa [deriveMask,ss] using run',uh,ext,eq'⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
