import PvsNP.ExtendedResolution

/-! An explicit unary-delimited bit format for extended-resolution
certificates. The first field is the number of gate records; each
record occupies four integer fields, and the remaining fields are
numbered resolution triples. Malformed and incomplete words reject. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution
open ResolutionProof (encodeNats readNats natWeight stepNats decodeSteps)

def recordNats (r : GateRecord) : List Nat := [r.arity,r.left,r.right,r.table]

def decodePrefix : Nat → List Nat → Option (List GateRecord × List Nat)
  | 0,ns => some ([],ns)
  | k+1,a::i::j::t::ns => (decodePrefix k ns).map fun (rs,rest) => (⟨a,i,j,t⟩::rs,rest)
  | _,_ => none

theorem prefix_roundtrip (rs : List GateRecord) (rest : List Nat) :
    decodePrefix rs.length (rs.flatMap recordNats++rest)=some (rs,rest) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simp [recordNats,decodePrefix,ih]

theorem prefix_length {k : Nat} {ns rest : List Nat} {rs : List GateRecord}
    (h : decodePrefix k ns=some (rs,rest)) :
    rs.length=k ∧ ns.length=4*k+rest.length := by
  induction k generalizing ns rs with
  | zero =>
    simp [decodePrefix] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | succ k ih =>
    rcases ns with _|⟨a,ns⟩
    · simp [decodePrefix] at h
    rcases ns with _|⟨i,ns⟩
    · simp [decodePrefix] at h
    rcases ns with _|⟨j,ns⟩
    · simp [decodePrefix] at h
    rcases ns with _|⟨t,ns⟩
    · simp [decodePrefix] at h
    cases e : decodePrefix k ns with
    | none => simp [decodePrefix,e] at h
    | some pair =>
      obtain ⟨gs,tail⟩ := pair
      simp [decodePrefix,e] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨cnt,len⟩ := ih e
      simp only [List.length_cons]
      omega

def encode (p : Certificate) : Bits :=
  encodeNats (p.records.length::p.records.flatMap recordNats++p.steps.flatMap stepNats)

def decode (word : Bits) : Option Certificate := do
  let ns ← readNats word 0
  match ns with
  | [] => none
  | k::ns =>
    let (rs,rest) ← decodePrefix k ns
    let ss ← decodeSteps rest
    some ⟨rs,ss⟩

theorem roundtrip (p : Certificate) : decode (encode p)=some p := by
  cases p with
  | mk rs ss =>
    simp [encode,decode,ResolutionProof.read_encode,prefix_roundtrip,ResolutionProof.steps_roundtrip]

theorem decoded_length {word : Bits} {p : Certificate} (h : decode word=some p) :
    1+5*p.records.length+3*p.steps.length≤word.length := by
  unfold decode at h
  cases e : readNats word 0 with
  | none => simp [e] at h
  | some ns =>
    cases ns with
    | nil => simp [e] at h
    | cons k ns =>
      cases r : decodePrefix k ns with
      | none => simp [e,r] at h
      | some pair =>
        obtain ⟨rs,rest⟩ := pair
        cases q : decodeSteps rest with
        | none => simp [e,r,q] at h
        | some ss =>
          simp [e,r,q] at h
          subst p
          obtain ⟨cnt,len⟩ := prefix_length r
          have stepLen := ResolutionProof.decode_steps_length q
          have mass := ResolutionProof.read_weight e
          have low := ResolutionProof.weight_ge_length ns
          simp only [natWeight,Nat.zero_add] at mass
          change 1+5*rs.length+3*ss.length≤word.length
          omega

def verifyWord (f : Formula) (word : Bits) : Bool :=
  match decode word with
  | none => false
  | some p => verify f p

theorem word_sound {f : Formula} {word : Bits} (ok : verifyWord f word=true) :
    ¬Satisfiable f := by
  cases e : decode word with
  | none => simp [verifyWord,e] at ok
  | some p => exact sound (by simpa [verifyWord,e] using ok)

theorem word_complete {f : Formula} (h : ¬Satisfiable f) :
    ∃ word,verifyWord f word=true := by
  obtain ⟨p,ok⟩ := complete h
  exact ⟨encode p,by simp [verifyWord,roundtrip,ok]⟩

theorem word_iff_unsat (f : Formula) : (∃ word,verifyWord f word=true) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,h⟩ => word_sound h,word_complete⟩

end PvsNP.CNF.ExtendedResolution
