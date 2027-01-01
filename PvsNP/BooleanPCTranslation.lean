import PvsNP.BooleanPCVariable

/-! Translate every accepted literal-multiplier calculation to
variable-only square-free PC, preserving degree and using at most
two instructions per source instruction (plus a final normalization).
The relation between the two traces records real numbered lines. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

def RowTransfer (n d : Nat) (src dst : List Poly) : Prop :=
  ∀ (i : Nat) (p : Poly),src[i]?=some p →
    ∃ (j : Nat) (q : Poly),dst[j]?=some q ∧ degreeOK n d p=true ∧
      degreeOK n d q=true ∧ Equivalent n q p

theorem variable_append (ss ts : List Step) :
    variableOnly (ss++ts)=(variableOnly ss && variableOnly ts) := by
  simp [variableOnly,List.all_append]

theorem transfer_next {n d : Nat} {f : Formula} {src dst : List Poly} {s : Step} {p : Poly}
    (h : RowTransfer n d src dst) (run : next n d f src s=some p) :
    ∃ (ss : List Step) (out : List Poly) (j : Nat) (q : Poly),
      variableOnly ss=true ∧ ss.length≤2 ∧ replay n d f ss dst=some out ∧
      out[j]?=some q ∧ degreeOK n d p=true ∧ degreeOK n d q=true ∧ Equivalent n q p := by
  unfold next at run
  cases rawEq : raw n d f src s with
  | none => simp [rawEq] at run
  | some r =>
    rw [rawEq] at run
    change (if degreeOK n d (reduce r) then some (reduce r) else none)=some p at run
    split at run
    next cap =>
      have pEq := Option.some.inj run
      subst p
      cases s with
      | input i =>
        simp only [raw] at rawEq
        cases eq : f[i]? with
        | none => simp [eq] at rawEq
        | some c =>
          rw [eq] at rawEq
          change (if (InterfaceTable.clauseScope c).length≤d then some (clauseFalse n c) else none)=some r at rawEq
          split at rawEq
          next guard =>
            have cEq := Option.some.inj rawEq
            subst r
            have nxt := next_input (rows := dst) eq guard cap
            exact ⟨[.input i],dst++[reduce (clauseFalse n c)],dst.length,reduce (clauseFalse n c),
              rfl,by simp,by simp [replay,nxt],by simp,cap,cap,fun _ _ => rfl⟩
          next => contradiction
      | add i j =>
        simp only [raw] at rawEq
        cases a : src[i]? with
        | none => simp [a] at rawEq
        | some x =>
          cases b : src[j]? with
          | none => simp [a,b] at rawEq
          | some y =>
            simp [a,b] at rawEq
            subst r
            obtain ⟨u,v,vr,xc,vc,ve⟩ := h i x a
            obtain ⟨w,z,zr,yc,zc,ze⟩ := h j y b
            obtain ⟨newCap,newEq⟩ := add_congr vc zc ve ze
            let q := reduce (v++z)
            have nxt := next_add (f := f) vr zr newCap
            exact ⟨[.add u w],dst++[q],dst.length,q,rfl,by simp,
              by simp [replay,nxt,q],by simp,cap,newCap,newEq⟩
      | multiply i l =>
        simp only [raw] at rawEq
        cases a : src[i]? with
        | none => simp [a] at rawEq
        | some x =>
          rw [a] at rawEq
          change (if l.index<n then some (mul x (literalFalse n l)) else none)=some r at rawEq
          split at rawEq
          next guard =>
            have eq := Option.some.inj rawEq
            subst r
            obtain ⟨u,v,vr,xc,vc,ve⟩ := h i x a
            obtain ⟨ss,out,j,q,only,len,rep,ref,qc,qequiv⟩ := variable_product_replay
              (f := f) vr xc vc ve guard cap
            exact ⟨ss,out,j,q,only,len,rep,ref,cap,qc,qequiv⟩
          next => contradiction
    next => contradiction

theorem transfer_extend {n d : Nat} {src dst out : List Poly} {p q : Poly} {j : Nat}
    (h : RowTransfer n d src dst) (pref : ∃ tail,out=dst++tail)
    (ref : out[j]?=some q) (pc : degreeOK n d p=true) (qc : degreeOK n d q=true)
    (eq : Equivalent n q p) :
    RowTransfer n d (src++[p]) out := by
  intro i r hr
  by_cases il : i<src.length
  · have old : src[i]?=some r := by rw [List.getElem?_append_left il] at hr; exact hr
    obtain ⟨k,v,vr,rc,vc,ve⟩ := h i r old
    obtain ⟨tail,e⟩ := pref
    exact ⟨k,v,by rw [e]; exact get_append_left vr,rc,vc,ve⟩
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hr
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at lt
    have pos : i=src.length := by omega
    have e : r=p := by rw [pos] at hr; simpa using hr.symm
    rw [e]
    exact ⟨j,q,ref,pc,qc,eq⟩

theorem transfer_replay {n d : Nat} {f : Formula} {src dst srcOut : List Poly} {steps : List Step}
    (h : RowTransfer n d src dst) (run : replay n d f steps src=some srcOut) :
    ∃ (ss : List Step) (out : List Poly),
      variableOnly ss=true ∧ ss.length≤2*steps.length ∧
        replay n d f ss dst=some out ∧ RowTransfer n d srcOut out := by
  induction steps generalizing src dst with
  | nil =>
    simp [replay] at run
    subst srcOut
    exact ⟨[],dst,rfl,by simp,rfl,h⟩
  | cons s steps ih =>
    simp only [replay] at run
    cases eq : next n d f src s with
    | none => simp [eq] at run
    | some p =>
      have nextRun : replay n d f steps (src++[p])=some srcOut := by simpa [eq] using run
      obtain ⟨ss,mid,j,q,only,len,rep,ref,pc,qc,sem⟩ := transfer_next h eq
      have h' := transfer_extend h (replay_prefix rep) ref pc qc sem
      obtain ⟨ts,out,only',len',rep',h''⟩ := ih h' nextRun
      refine ⟨ss++ts,out,?_,?_,?_,h''⟩
      · rw [variable_append,only,only']
        rfl
      · simp
        omega
      · rw [replay_append,rep]
        exact rep'

theorem variable_refutation_translation {n d : Nat} {f : Formula} {steps : List Step}
    (h : Calculus.verify n d f steps=true) :
    ∃ ss,variableVerify n d f ss=true ∧ ss.length≤2*steps.length+2 := by
  obtain ⟨bd,ok⟩ := Bool.and_eq_true_iff.mp h
  cases r : replay n d f steps [] with
  | none => simp [r] at ok
  | some src =>
    rw [r] at ok
    have mem := List.contains_iff_mem.mp ok
    obtain ⟨i,il,e⟩ := List.mem_iff_getElem.mp mem
    have ref : src[i]?=some (constant n 1) := by rw [List.getElem?_eq_getElem il,e]
    obtain ⟨ss,out,only,len,run,rel⟩ := transfer_replay
      (by simp [RowTransfer] : RowTransfer n d [] []) r
    obtain ⟨j,q,qr,pc,qc,eq⟩ := rel i _ ref
    let zero := reduce (q++q)
    have zc : degreeOK n d zero=true := cap_reduce (cap_append qc qc)
    have add := next_add (f := f) qr qr zc
    have zr : (out++[zero])[out.length]?=some zero := by simp
    have final : reduce (q++zero)=constant n 1 := by
      apply reduced_constant (fun t ht => (List.mem_append.mp ht).elim (degreeOK_fits qc t) (degreeOK_fits zc t))
      intro a al
      rw [eval_append,odd_add,eq a al,show odd (eval a zero)=false by
        rw [odd_reduce,eval_append,odd_add]; cases odd (eval a q) <;> rfl]
      cases odd (eval a (constant n 1)) <;> rfl
    have fc : degreeOK n d (reduce (q++zero))=true := by rw [final]; exact pc
    have add' := next_add (f := f) (get_append_left (ys := [zero]) qr) zr fc
    let ts := ss++[.add j j,.add j out.length]
    have replayed : replay n d f ts []=some (out++[zero]++[constant n 1]) := by
      unfold ts
      rw [replay_append,run]
      change (next n d f out (.add j j)) >>= (fun p =>
        next n d f (out++[p]) (.add j out.length) >>= fun q => some (out++[p]++[q]))=_
      rw [show next n d f out (.add j j)=some zero from add]
      change (next n d f (out++[zero]) (.add j out.length) >>= fun p => some (out++[zero]++[p]))=_
      rw [add',final]
      rfl
    have verify : Calculus.verify n d f ts=true := by
      unfold Calculus.verify
      rw [bd,replayed]
      simp
    refine ⟨ts,Bool.and_eq_true_iff.mpr ⟨?_,verify⟩,?_⟩
    · rw [show variableOnly ts=(variableOnly ss && variableOnly [.add j j,.add j out.length]) from variable_append ..,only]
      rfl
    · simp [ts]
      omega

theorem variable_refutation_iff {n d : Nat} {f : Formula} :
    (∃ ss,variableVerify n d f ss=true) ↔ ∃ ss,Calculus.verify n d f ss=true := by
  constructor
  · rintro ⟨ss,h⟩
    exact ⟨ss,(Bool.and_eq_true_iff.mp h).2⟩
  · rintro ⟨ss,h⟩
    obtain ⟨ts,ok,_⟩ := variable_refutation_translation h
    exact ⟨ts,ok⟩

theorem variable_detect_iff {n d : Nat} {f : Formula} :
    detect n d f=true ↔ ∃ ss,variableVerify n d f ss=true := by
  rw [←exported_iff_detect,exported_iff_numbered,variable_refutation_iff]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
