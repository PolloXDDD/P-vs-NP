import PvsNP.ResolutionTraceLayout

/-! The static certificate validates one persistent rectangular
database against all local appends. This is equivalent to the
sequential normalized resolution checker. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open Mask (Row DB Rect rowBits bit)

theorem mask_step_append {width : Nat} {f g : DB} {s : Step}
    (h : Mask.step width f s=some g) : ∃ r,g=f++[r] := by
  unfold Mask.step at h
  cases ep : f[s.pos]? with
  | none => simp [ep] at h
  | some p =>
    cases en : f[s.neg]? with
    | none => simp [ep,en] at h
    | some n =>
      by_cases v : Mask.validRow s.pivot p n=true
      · have e : f++[Mask.rowResolve width s.pivot p n]=g := by simpa [ep,en,v] using h
        exact ⟨_,e.symm⟩
      · simp [ep,en,v] at h

structure TraceOK (width : Nat) (f : DB) (ss : List Step) (g : DB) : Prop where
  length : g.length=f.length+ss.length
  begin_eq : g.take f.length=f
  local_eq : ∀ j (hj : j<ss.length),
    Mask.step width (g.take (f.length+j)) ss[j]=some (g.take (f.length+j+1))

theorem run_trace {width : Nat} {f g : DB} {ss : List Step}
    (h : Mask.run width f ss=some g) : TraceOK width f ss g := by
  induction ss generalizing f with
  | nil =>
    have e : f=g := Option.some.inj h
    subst g
    exact ⟨by simp,by simp,fun _ hj => False.elim (by simp at hj)⟩
  | cons s ss ih =>
    cases e : Mask.step width f s with
    | none => simp [Mask.run,e] at h
    | some t =>
      have h' : Mask.run width t ss=some g := by simpa [Mask.run,e] using h
      obtain ⟨len,beg,loc⟩ := ih h'
      obtain ⟨r,tr⟩ := mask_step_append e
      have tl : t.length=f.length+1 := by simp [tr]
      have pre : g.take f.length=f := by
        have eq := congrArg (List.take f.length) beg
        simpa [List.take_take,tr,tl,Nat.min_eq_left (Nat.le_add_right _ _)] using eq
      refine ⟨by rw [len,tl,List.length_cons]; omega,pre,?_⟩
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero,List.getElem_cons_zero]
        rw [pre,e,←tl,beg]
      | succ j =>
        have lt : j<ss.length := by simpa using hj
        have eq : f.length+(j+1)=t.length+j := by omega
        simpa only [List.getElem_cons_succ,eq] using loc j lt

theorem trace_run {width : Nat} {f g : DB} {ss : List Step}
    (h : TraceOK width f ss g) : Mask.run width f ss=some g := by
  induction ss generalizing f with
  | nil =>
    have len : g.length=f.length := by simpa using h.length
    have e : g=f := by simpa [←len] using h.begin_eq
    subst g
    rfl
  | cons s ss ih =>
    let t := g.take (f.length+1)
    have first : Mask.step width f s=some t := by
      have e := h.local_eq 0 (by simp)
      simpa [t,h.begin_eq] using e
    have tl : t.length=f.length+1 := by
      have len := h.length
      change (g.take (f.length+1)).length=f.length+1
      rw [List.length_take,Nat.min_eq_left (by rw [len,List.length_cons]; omega)]
    have tail : TraceOK width t ss g := by
      refine ⟨by rw [tl,h.length,List.length_cons]; omega,by rw [tl],?_⟩
      intro j hj
      have e := h.local_eq (j+1) (by simp; omega)
      have eq : f.length+(j+1)=t.length+j := by omega
      simpa only [List.getElem_cons_succ,eq] using e
    simp [Mask.run,first,ih tail]

theorem original_clause_at (s : Shape) (p : Bits) (j : Nat) (h : j<s.m) :
    (original s p)[j]'(by rw [original_length]; exact h)=originalClause s p j := by
  simp [original]

theorem has_slot_exact (s : Shape) (p : Bits) (j i : Nat) (b : Bool) :
    hasSlot s p j i b=VariableElimination.has i b (originalClause s p j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasSlot,List.any_eq_true,VariableElimination.has_exact,originalClause]
  constructor
  · rintro ⟨k,_,h⟩
    have e : slotActive (literalSlot s p j k.val)=true ∧
        (slotLiteral (literalSlot s p j k.val)).index=i ∧
        (slotLiteral (literalSlot s p j k.val)).positive=b := by
      simpa [Bool.and_assoc] using h
    refine ⟨_,List.mem_filterMap.mpr ⟨k.val,List.mem_range.mpr k.isLt,?_⟩,e.2.1,e.2.2⟩
    simp [e.1]
  · rintro ⟨l,hl,idx,sgn⟩
    obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp hl
    have lt := List.mem_range.mp hk
    by_cases act : slotActive (literalSlot s p j k)=true
    · simp [act] at eq
      subst l
      exact ⟨⟨k,lt⟩,by simp,by simp [act,idx,sgn]⟩
    · simp [act] at eq

theorem initial_exact (s : Shape) (p : Bits) (j : Nat) :
    initialOK s p j=true ↔ getRow s.width (dbWord s p) j=Mask.encodeRow s.width (originalClause s p j) := by
  constructor
  · intro h
    unfold getRow Mask.encodeRow
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    have e := List.all_eq_true.mp h (⟨i,lt⟩ : Fin s.width) (by simp)
    have ep : bit s.width (dbWord s p) j i true=VariableElimination.has i true (originalClause s p j) := by
      simpa [has_slot_exact] using (Bool.and_eq_true_iff.mp e).1
    have en : bit s.width (dbWord s p) j i false=VariableElimination.has i false (originalClause s p j) := by
      simpa [has_slot_exact] using (Bool.and_eq_true_iff.mp e).2
    rw [ep,en]
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    have ep := congrArg (fun r => Mask.hasBit r i.val true) h
    have en := congrArg (fun r => Mask.hasBit r i.val false) h
    rw [row_has _ _ _ _ _ i.isLt,Mask.row_has _ _ _ _ i.isLt] at ep en
    simp [has_slot_exact,ep,en]

theorem valid_exact (width rows : Nat) (db : Bits) (st : Step) :
    Mask.flatValid width rows db st=true ↔
      st.pos<rows ∧ st.neg<rows ∧
      Mask.validRow st.pivot (getRow width db st.pos) (getRow width db st.neg)=true := by
  by_cases h : st.pivot<width
  · unfold Mask.flatValid Mask.validRow
    simp [h,row_has width db _ _ _ h,Bool.and_assoc]
  · have e := row_has_absent width db st.pos st.pivot true (by omega)
    simp [Mask.flatValid,h,Mask.validRow,e]

theorem resolved_exact (width : Nat) (db : Bits) (st : Step) :
    Mask.flatResolved width db st=rowBits (Mask.rowResolve width st.pivot
      (getRow width db st.pos) (getRow width db st.neg)) := by
  unfold Mask.flatResolved Mask.rowResolve
  rw [Mask.row_bits_map]
  have eq : List.range width=(List.finRange width).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [eq,List.flatMap_map]
  congr 1
  funext i
  have lt := i.isLt
  have h (j : Nat) : Mask.entry (getRow width db j) i.val=
      (bit width db j i.val true,bit width db j i.val false) := by
    simp [Mask.entry,getRow,lt]
  rw [h,h]
  by_cases e : i.val=st.pivot <;> simp [e,Mask.join]

theorem empty_exact (s : Shape) (p : Bits) (j : Nat) :
    emptyOK s p j=Mask.emptyRow (getRow s.width (dbWord s p) j) := by
  unfold emptyOK Mask.emptyRow getRow
  have e : List.range s.width=(List.finRange s.width).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [e,List.map_map,List.all_map]
  rfl

theorem derived_exact (s : Shape) (p : Bits) (i : Nat) (hi : i<s.d) :
    derivedOK s p i=true ↔
      Mask.step s.width ((getDB s p).take (s.m+i)) (getStep s p i)=
        some ((getDB s p).take (s.m+i+1)) := by
  let g := getDB s p
  let st := getStep s p i
  let k := s.m+i
  have len : g.length=s.rows := db_length s p
  have lt : k<g.length := by rw [len]; dsimp [k,Shape.rows]; omega
  have tl : (g.take k).length=k := by simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  have succ : g.take (k+1)=g.take k++[g[k]'lt] := List.take_succ_eq_append_getElem lt
  have rowEq (j : Nat) (hj : j<g.length) : g[j]=getRow s.width (dbWord s p) j := by
    exact row_at s p j (by rwa [len] at hj)
  change (Mask.flatValid s.width k (dbWord s p) st &&
    (Mask.flatResolved s.width (dbWord s p) st == rowBits (getRow s.width (dbWord s p) k)))=true ↔
      Mask.step s.width (g.take k) st=some (g.take (k+1))
  rw [Bool.and_eq_true_iff,valid_exact,resolved_exact,beq_iff_eq]
  unfold Mask.step
  by_cases hp : st.pos<k
  · by_cases hn : st.neg<k
    · have hp' : st.pos<g.length := by omega
      have hn' : st.neg<g.length := by omega
      have ep : (g.take k)[st.pos]?=some (getRow s.width (dbWord s p) st.pos) := by
        rw [List.getElem?_eq_getElem (by rw [tl]; exact hp)]
        simp [List.getElem_take,rowEq _ hp']
      have en : (g.take k)[st.neg]?=some (getRow s.width (dbWord s p) st.neg) := by
        rw [List.getElem?_eq_getElem (by rw [tl]; exact hn)]
        simp [List.getElem_take,rowEq _ hn']
      rw [ep,en,succ,rowEq k lt]
      simp only [hp,hn,true_and]
      by_cases v : Mask.validRow st.pivot (getRow s.width (dbWord s p) st.pos)
          (getRow s.width (dbWord s p) st.neg)=true
      · simp [v]
        exact ⟨Mask.row_bits_injective,congrArg rowBits⟩
      · simp [v]
    · have e : (g.take k)[st.neg]?=none := List.getElem?_eq_none (by rw [tl]; omega)
      cases a : (g.take k)[st.pos]? <;> simp [hn,e]
  · have e : (g.take k)[st.pos]?=none := List.getElem?_eq_none (by rw [tl]; omega)
    simp [hp,e]

theorem begin_exact (s : Shape) (p : Bits) :
    (List.finRange s.m).all (fun j => initialOK s p j.val)=true ↔
      (getDB s p).take s.m=(original s p).map (Mask.encodeRow s.width) := by
  rw [List.all_eq_true]
  constructor
  · intro h
    apply List.ext_getElem
    · simp [db_length,original_length,Shape.rows,Nat.min_eq_left (Nat.le_add_right _ _)]
    · intro i hi hj
      have lt : i<s.m := by simpa [original_length] using hj
      rw [List.getElem_take,row_at s p i (by dsimp [Shape.rows]; omega),List.getElem_map,original_clause_at s p i lt]
      exact (initial_exact s p i).mp (h ⟨i,lt⟩ (by simp))
  · intro h j _
    apply (initial_exact s p j.val).mpr
    have e := congrArg (fun l : DB => l[j.val]?) h
    have hj : j.val<((getDB s p).take s.m).length := by simp [db_length,Shape.rows]
    have hk : j.val<((original s p).map (Mask.encodeRow s.width)).length := by simp [original_length]
    rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,List.getElem_take,
      row_at s p j.val (by dsimp [Shape.rows]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)),
      List.getElem_map,original_clause_at s p j.val j.isLt] at e
    exact Option.some.inj e

theorem body_sound {x : Bits} {s : Shape} {p : Bits} (h : bodyOK x s p=true) :
    ∃ f : Formula,formulaCode f=x ∧ ¬Satisfiable f := by
  simp only [bodyOK,Bool.and_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,code⟩,start⟩,der⟩,emp⟩ := h
  let f := original s p
  let g := getDB s p
  let ss := getSteps s p
  let db := f.map (Mask.encodeRow s.width)
  have len : db.length=s.m := by simp [db,f,original_length]
  have tr : TraceOK s.width db ss g := by
    refine ⟨by simp [g,ss,db_length,steps_length,len,Shape.rows],?_,?_⟩
    · rw [len]; exact (begin_exact s p).mp start
    · intro j hj
      have lt : j<s.d := by simpa [ss,steps_length] using hj
      have ok := List.all_eq_true.mp der (⟨j,lt⟩ : Fin s.d) (by simp)
      rw [len,step_at s p j lt]
      exact (derived_exact s p j lt).mp ok
  have run := trace_run tr
  have em : g.any Mask.emptyRow=true := by
    obtain ⟨j,_,ok⟩ := List.any_eq_true.mp emp
    apply List.any_eq_true.mpr
    refine ⟨getRow s.width (dbWord s p) j.val,?_,?_⟩
    · exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩
    · exact (empty_exact s p j.val).symm ▸ ok
  have checked : Mask.verify s.width f ss=true := by
    simp [Mask.verify,db,run,em]
  refine ⟨f,code,?_⟩
  rw [Mask.verify_exact s.width f ss (original_bounded s p)] at checked
  exact ResolutionProof.sound checked

theorem sound {x w : Bits} (h : verify x w=true) :
    ∃ f : Formula,formulaCode f=x ∧ ¬Satisfiable f :=
  body_sound (Bool.and_eq_true_iff.mp h).2

end PvsNP.CNF.ResolutionProof.Trace
