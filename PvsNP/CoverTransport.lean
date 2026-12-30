import PvsNP.CoverTable

/-! Concrete unary-header transport for the polynomial-size coverage
table. The decoder checks its dimensions and reconstructs every row. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable

def Rectangular (m : Nat) (rs : List Row) : Prop :=
  ∀ r∈rs, r.1.length=m ∧ r.2.length=m

theorem compile_rectangular (f : Formula) (order : List Nat) :
    Rectangular f.length (compile f order) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨vector_length ..,vector_length ..⟩

def decodeRows (m : Nat) : Nat → Bits → List Row
  | 0,_ => []
  | n+1,bs => (bs.take m,(bs.drop m).take m)::decodeRows m n (bs.drop (2*m))

theorem rectangular_payload {m : Nat} {rs : List Row} (r : Rectangular m rs) :
    (payload rs).length=2*m*rs.length := by
  induction rs with
  | nil => simp [payload]
  | cons x xs ih =>
    obtain ⟨l,h⟩ := r x (by simp)
    have tail := ih (fun y hy => r y (by simp [hy]))
    simp only [payload,List.flatMap_cons,List.length_append,List.length_cons] at *
    rw [l,h,tail,Nat.mul_add,Nat.mul_one]
    omega

theorem decode_payload {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    decodeRows m rs.length (payload rs)=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨l,h⟩ := rect r (by simp)
    have tail := ih (fun x hx => rect x (by simp [hx]))
    have a : (r.1++r.2++payload rs).take m=r.1 := by
      rw [List.append_assoc,←l,List.take_left]
    have b : ((r.1++r.2++payload rs).drop m).take m=r.2 := by
      have drop : (r.1++r.2++payload rs).drop m=r.2++payload rs := by
        rw [List.append_assoc,←l,List.drop_left]
      rw [drop,←h,List.take_left]
    have d : (r.1++r.2++payload rs).drop (2*m)=payload rs := by
      have len : (r.1++r.2).length=2*m := by simp [l,h]; omega
      rw [←len,List.drop_left]
    change ((r.1++r.2++payload rs).take m,
      ((r.1++r.2++payload rs).drop m).take m)::
      decodeRows m rs.length ((r.1++r.2++payload rs).drop (2*m))=r::rs
    rw [a,b,d,tail]

def readNat : Bits → Option (Nat × Bits)
  | [] => none
  | false::bs => some (0,bs)
  | true::bs => (readNat bs).map fun (n,rest) => (n+1,rest)

theorem readNat_header (n : Nat) (bs : Bits) :
    readNat (List.replicate n true++false::bs)=some (n,bs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,readNat,ih]

def encode (m : Nat) (rs : List Row) : Bits :=
  List.replicate m true ++ false :: (List.replicate rs.length true ++ false :: payload rs)

def decode (bs : Bits) : Option (Nat × List Row) := do
  let (m,tail) ← readNat bs
  let (n,data) ← readNat tail
  if data.length=2*m*n then some (m,decodeRows m n data) else none

theorem transport_roundtrip {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    decode (encode m rs)=some (m,rs) := by
  simp [decode,encode,readNat_header,rectangular_payload rect,decode_payload rect]

def PackedNonempty (bs : Bits) : Prop :=
  ∃ m rs, decode bs=some (m,rs) ∧ Nonempty m rs

def canonicalCode (f : Formula) : Bits :=
  encode f.length (compile f (canonicalOrder f))

theorem canonical_transport (f : Formula) :
    PackedNonempty (canonicalCode f) ↔ Satisfiable f := by
  have decodeEq := transport_roundtrip (compile_rectangular f (canonicalOrder f))
  change decode (canonicalCode f)=_ at decodeEq
  unfold PackedNonempty
  rw [decodeEq]
  simp only [Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨m,rs,⟨rfl,rfl⟩,h⟩
    exact (canonical_nonempty _).mp h
  · intro h
    exact ⟨_,_,⟨rfl,rfl⟩,(canonical_nonempty _).mpr h⟩

theorem canonical_code_size (f : Formula) :
    (canonicalCode f).length≤
      2*(formulaCode f).length*(formulaCode f).length+2*(formulaCode f).length+2 := by
  have b := canonical_payload_bound f
  have v : (canonicalOrder f).length≤(formulaCode f).length := by
    simp [canonicalOrder]
    omega
  have m : f.length≤(formulaCode f).length := by
    rw [CNF.formula_length]; omega
  unfold canonicalCode encode
  simp only [List.length_append,List.length_replicate,List.length_cons]
  rw [show (compile f (canonicalOrder f)).length=(canonicalOrder f).length by simp [compile]]
  omega

/-- A counterexample to exchanging a single common word for
independent words on every clause. Each singleton clause is
satisfiable, but the two together are inconsistent. -/
def opposed : Formula := [[⟨0,true⟩],[⟨0,false⟩]]

theorem opposed_individual : ∀ c∈opposed, ∃ a : Nat → Bool, VariableElimination.holds a c := by
  intro c hc
  simp [opposed] at hc
  rcases hc with rfl | rfl
  · exact ⟨fun _ => true,⟨⟨0,true⟩,by simp,rfl⟩⟩
  · exact ⟨fun _ => false,⟨⟨0,false⟩,by simp,rfl⟩⟩

theorem opposed_not_packed : ¬ PackedNonempty (canonicalCode opposed) := by
  intro h
  obtain ⟨a,ha⟩ := (canonical_transport opposed).mp h
  have one := ha [⟨0,true⟩] (by simp [opposed])
  have zero := ha [⟨0,false⟩] (by simp [opposed])
  simp at one zero
  rw [one] at zero
  contradiction

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable
