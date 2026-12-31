import PvsNP.ResolutionCost

/-! Concrete unary-delimited proof words. The width cap occupies
its actual number of bits; references and pivots are not free
unbounded integers. Parsing rejects incomplete triples and an
unterminated integer. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

def unary (n : Nat) : Bits := List.replicate n true++[false]

def encodeNats (ns : List Nat) : Bits := ns.flatMap unary

def readNats : Bits → Nat → Option (List Nat)
  | [],k => if k=0 then some [] else none
  | true::xs,k => readNats xs (k+1)
  | false::xs,k => (readNats xs 0).map (k::·)

theorem read_unary (n k : Nat) (xs : Bits) :
    readNats (unary n++xs) k=(readNats xs 0).map ((k+n)::·) := by
  induction n generalizing k with
  | zero => simp [unary,readNats]
  | succ n ih =>
    simp only [unary,List.replicate_succ,List.cons_append,readNats]
    change readNats (unary n++xs) (k+1)=_
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1)

theorem read_encode (ns : List Nat) : readNats (encodeNats ns) 0=some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change readNats (unary n++encodeNats ns) 0=some (n::ns)
    rw [read_unary,ih]
    simp

/-- Exact length represented by a successfully decoded list. -/
def natWeight : List Nat → Nat
  | [] => 0
  | n::ns => n+1+natWeight ns

theorem read_weight {xs : Bits} {k : Nat} {ns : List Nat}
    (h : readNats xs k=some ns) : natWeight ns=k+xs.length := by
  induction xs generalizing k ns with
  | nil =>
    unfold readNats at h
    split at h
    · rename_i hk
      simp at h
      subst ns
      simp [natWeight,hk]
    · contradiction
  | cons b xs ih =>
    cases b with
    | true =>
      have e := ih h
      simp only [List.length_cons]
      omega
    | false =>
      cases e : readNats xs 0 with
      | none => simp [readNats,e] at h
      | some ys =>
        simp [readNats,e] at h
        subst ns
        have r := ih e
        simp only [natWeight,List.length_cons]
        omega

def stepNats (s : Step) : List Nat := [s.pivot,s.pos,s.neg]

def decodeSteps : List Nat → Option (List Step)
  | x::p::n::ns => (decodeSteps ns).map (⟨x,p,n⟩::·)
  | [] => some []
  | _ => none

theorem steps_roundtrip (ss : List Step) : decodeSteps (ss.flatMap stepNats)=some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s
    simp [stepNats,decodeSteps,ih]

theorem decode_steps_length {ns : List Nat} {ss : List Step}
    (h : decodeSteps ns=some ss) : ns.length=3*ss.length := by
  induction ns using decodeSteps.induct generalizing ss with
  | case1 x p n ns ih =>
    cases e : decodeSteps ns with
    | none => simp [decodeSteps,e] at h
    | some ts =>
      simp [decodeSteps,e] at h
      subst ss
      have z := ih e
      simp only [List.length_cons]
      omega
  | case2 => simp [decodeSteps] at h; subst ss; rfl
  | case3 ns hnot hn =>
    cases ns with
    | nil => exact False.elim (hn rfl)
    | cons x ns =>
      cases ns with
      | nil => simp [decodeSteps] at h
      | cons p ns =>
        cases ns with
        | nil => simp [decodeSteps] at h
        | cons n ns => exact False.elim (hnot x p n ns rfl)

def encodeProof (cap : Nat) (ss : List Step) : Bits :=
  encodeNats (cap::ss.flatMap stepNats)

def decodeProof (w : Bits) : Option (Nat × List Step) := do
  let ns ← readNats w 0
  match ns with
  | [] => none
  | cap::rest => (decodeSteps rest).map (fun ss => (cap,ss))

theorem proof_roundtrip (cap : Nat) (ss : List Step) :
    decodeProof (encodeProof cap ss)=some (cap,ss) := by
  simp [decodeProof,encodeProof,read_encode,steps_roundtrip]

theorem weight_ge_length (ns : List Nat) : ns.length≤natWeight ns := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    simp only [List.length_cons,natWeight]
    omega

theorem decoded_bounds {w : Bits} {cap : Nat} {ss : List Step}
    (h : decodeProof w=some (cap,ss)) : cap+1+3*ss.length≤w.length := by
  unfold decodeProof at h
  cases e : readNats w 0 with
  | none => simp [e] at h
  | some ns =>
    cases ns with
    | nil => simp [e] at h
    | cons c ns =>
      cases es : decodeSteps ns with
      | none => simp [e,es] at h
      | some ts =>
        simp [e,es] at h
        obtain ⟨rfl,rfl⟩ := h
        have len := decode_steps_length es
        have mass := read_weight e
        have le := weight_ge_length ns
        simp only [natWeight,Nat.zero_add] at mass
        omega

def verifyWord (f : Formula) (w : Bits) : Bool :=
  match decodeProof w with
  | none => false
  | some (cap,ss) => verifyCapped cap f ss

theorem word_sound {f : Formula} {w : Bits} (h : verifyWord f w=true) :
    ¬Satisfiable f := by
  unfold verifyWord at h
  cases e : decodeProof w with
  | none => simp [e] at h
  | some r =>
    obtain ⟨cap,ss⟩ := r
    exact capped_sound (by simpa [e] using h)

theorem word_complete {f : Formula} (h : ¬Satisfiable f) :
    ∃ w,verifyWord f w=true := by
  obtain ⟨cap,ss,ok⟩ := capped_complete h
  exact ⟨encodeProof cap ss,by simp [verifyWord,proof_roundtrip,ok]⟩

theorem word_iff_unsat (f : Formula) : (∃ w,verifyWord f w=true) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,h⟩ => word_sound h,word_complete⟩

end PvsNP.CNF.ResolutionProof
