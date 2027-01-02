import PvsNP.WidthThreeSize

/-! A static width-reduction certificate contains the original
clause slots and an accepted extended trace of the transformed
width-three formula. The verifier compares the reconstructed
source code with the actual input word before using the reduction. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open ResolutionProof.Trace (Shape original encodeOriginal original_code_length original_decode)
open ResolutionProof (encodeNats unary)
open ResolutionProof.Mask (field tails)
open PolyBounds

def shape (w : Bits) : Shape := ⟨field w 0,field w 1,0⟩
def slots (w : Bits) : Bits := (tails 2 w).take (shape w).origSize
def inner (w : Bits) : Bits := (tails 2 w).drop (shape w).origSize
def sourceFormula (w : Bits) : Formula := original (shape w) (slots w)

def verify (x w : Bits) : Bool :=
  ExtendedResolution.Trace.outerHeaderOK w &&
    (shape w).q==x.length && (shape w).m≤(shape w).q &&
    (slots w).length==(shape w).origSize &&
    formulaCode (sourceFormula w)==x &&
    ExtendedResolution.Trace.verify (formulaCode (transformed x.length (shape w) (slots w))) (inner w)

theorem sound_canonical {f : Formula} {w : Bits}
    (h : verify (formulaCode f) w=true) : ¬Satisfiable f := by
  simp only [verify,Bool.and_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,code⟩,checked⟩ := h
  have e : sourceFormula w=f := formula_code_injective code
  have bd : BooleanPolynomial.Bounded (formulaCode f).length (original (shape w) (slots w)) := by
    change BooleanPolynomial.Bounded (formulaCode f).length (sourceFormula w)
    rw [e]
    exact fun c hc l hl => lit_lt_formula hc hl
  intro sat
  have unsat := ExtendedResolution.Trace.sound_canonical checked
  have origSat : Satisfiable (sourceFormula w) := e.symm ▸ sat
  exact unsat ((transformed_sat bd).mpr origSat)

def sourceShape (f : Formula) : Shape := ⟨(formulaCode f).length,f.length,0⟩
def sourceSlots (f : Formula) : Bits := encodeOriginal (formulaCode f).length f
def reducedFormula (f : Formula) : Formula :=
  transformed (formulaCode f).length (sourceShape f) (sourceSlots f)

theorem source_fit (f : Formula) : ∀ c∈f,∀ l∈c,l.index≤(formulaCode f).length :=
  fun _c hc _l hl => Nat.le_of_lt (lit_lt_formula hc hl)

theorem source_slots_length (f : Formula) :
    (sourceSlots f).length=(sourceShape f).origSize := by
  unfold sourceSlots sourceShape Shape.origSize Shape.slotSize
  exact original_code_length _ _ (source_fit f)

theorem source_decodes (f : Formula) :
    original (sourceShape f) (sourceSlots f)=f := by
  have h := original_decode (formulaCode f).length f 0 []
    (fun c hc => ResolutionProof.Trace.clause_code_bound f c hc) (source_fit f)
  simpa [sourceShape,sourceSlots] using h

theorem reduced_formula_sat (f : Formula) : Satisfiable (reducedFormula f) ↔ Satisfiable f := by
  unfold reducedFormula
  have bd : BooleanPolynomial.Bounded (formulaCode f).length
      (original (sourceShape f) (sourceSlots f)) := by
    rw [source_decodes]
    exact fun c hc l hl => lit_lt_formula hc hl
  rw [transformed_sat bd,source_decodes]

theorem reduced_formula_width (f : Formula) : ∀ c∈reducedFormula f,c.length≤3 :=
  reduced_width _ _

theorem reduced_formula_size (f : Formula) :
    (formulaCode (reducedFormula f)).length≤widthCap (formulaCode f).length := by
  apply transformed_code_bound (n := (formulaCode f).length) (s := sourceShape f) (p := sourceSlots f) (Nat.le_refl _) (ResolutionProof.clause_count_encoded f)
  rw [source_decodes]
  exact fun c hc l hl => lit_lt_formula hc hl

def encode (f : Formula) (cert : Bits) : Bits :=
  encodeNats [(formulaCode f).length,f.length]++sourceSlots f++cert

theorem encoded_header (f : Formula) (cert : Bits) :
    ExtendedResolution.Trace.outerHeaderOK (encode f cert)=true ∧
      shape (encode f cert)=sourceShape f ∧ tails 2 (encode f cert)=sourceSlots f++cert := by
  have e : encode f cert=unary (formulaCode f).length++(unary f.length++(sourceSlots f++cert)) := by
    simp [encode,encodeNats,List.append_assoc]
  rw [e]
  constructor
  · simp only [ExtendedResolution.Trace.outerHeaderOK,ResolutionProof.Mask.tails,
      ResolutionProof.Mask.drop_unary,ResolutionProof.Mask.delim_unary,beq_self_eq_true,Bool.and_true]
  · simp [shape,sourceShape,ResolutionProof.Mask.field,ResolutionProof.Mask.tails,
      ResolutionProof.Mask.leading_unary,ResolutionProof.Mask.drop_unary]

theorem encoded_regions (f : Formula) (cert : Bits) :
    slots (encode f cert)=sourceSlots f ∧ inner (encode f cert)=cert := by
  obtain ⟨_,s,p⟩ := encoded_header f cert
  unfold slots inner
  rw [s,p,←source_slots_length]
  simp

theorem encode_verified {f : Formula} {cert : Bits}
    (ok : ExtendedResolution.Trace.verify (formulaCode (reducedFormula f)) cert=true) :
    verify (formulaCode f) (encode f cert)=true := by
  obtain ⟨header,s,_⟩ := encoded_header f cert
  obtain ⟨a,b⟩ := encoded_regions f cert
  have c := ResolutionProof.clause_count_encoded f
  unfold verify sourceFormula
  rw [header,s,a,b,source_slots_length,source_decodes]
  have yes : ExtendedResolution.Trace.verify
      (formulaCode (transformed (formulaCode f).length (sourceShape f) (sourceSlots f))) cert=true := ok
  rw [yes]
  simp [sourceShape,c]

def slotCap (n : Nat) : Nat := 2*n+2+(n+2)*n*n

theorem slot_cap_poly : Poly slotCap := by
  unfold slotCap
  exact add (add (mul (const 2) identity) (const 2))
    (mul (mul (add identity (const 2)) identity) identity)

theorem encode_size (f : Formula) (cert : Bits) :
    (encode f cert).length≤slotCap (formulaCode f).length+cert.length := by
  unfold encode slotCap
  rw [List.length_append,List.length_append,ResolutionProof.encode_nats_length,source_slots_length]
  simp only [ResolutionProof.natWeight,sourceShape,Shape.origSize,Shape.slotSize]
  let n := (formulaCode f).length
  have c : f.length≤n := ResolutionProof.clause_count_encoded f
  have h : (n+2)*(n*f.length)≤(n+2)*n*n := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_left ((n+2)*n) c
  change n+1+(f.length+1+0)+(n+2)*(n*f.length)+cert.length≤2*n+2+(n+2)*n*n+cert.length
  omega

/-- A polynomial width-three proof bound supplies a polynomial
certificate-size bound for arbitrary original CNF words. -/
theorem width_short_certificates
    (short : ExtendedPC.WidthThreePolynomialBounded ExtendedResolution.verifyWord) :
    ∃ b : Bound,∀ f,¬Satisfiable f→∃ w,verify (formulaCode f) w=true ∧
      w.length≤b.atSize (formulaCode f).length := by
  obtain ⟨a,A⟩ := short
  obtain ⟨e,E⟩ := comp ExtendedResolution.Trace.extended_trace_cap_poly
    (add identity (ofBound a))
  obtain ⟨b,B⟩ := add slot_cap_poly (comp (ofBound e) width_cap_poly)
  refine ⟨b,?_⟩
  intro f unsat
  let F := reducedFormula f
  have no : ¬Satisfiable F := fun h => unsat ((reduced_formula_sat f).mp h)
  obtain ⟨source,accepted,sz⟩ := A F (reduced_formula_width f) no
  obtain ⟨cert,ok,len⟩ := ExtendedResolution.Trace.convert_extended_word accepted
  have bound : cert.length≤e.atSize (formulaCode F).length :=
    Nat.le_trans len (Nat.le_trans (ExtendedResolution.Trace.extended_trace_cap_mono
      (Nat.add_le_add_left sz _)) (E _))
  have c : (formulaCode F).length≤widthCap (formulaCode f).length := reduced_formula_size f
  refine ⟨encode f cert,encode_verified ok,?_⟩
  exact Nat.le_trans (encode_size f cert)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans bound (e.mono c)) _) (B _))

end PvsNP.CNF.WidthThree
