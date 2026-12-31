import PvsNP.AffineFourierRelativeEvent

/-! The pivot positions of a Gaussian plan provide a transversal
to its homogeneous kernel. Seed and pivot coordinate words together
parameterize the full cube without enumerating it in the solver. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def pivotCount : Plan → Nat
  | .done => 0
  | .free t => pivotCount t
  | .pivot _ t => pivotCount t+1

theorem pivot_free_width (p : Plan) : pivotCount p+p.freeCount=p.width := by
  induction p with
  | done => rfl
  | free t ih => simp only [pivotCount,Plan.freeCount,Plan.width]; omega
  | pivot r t ih => simp only [pivotCount,Plan.freeCount,Plan.width]; omega

def representative : Plan → Bits → Bits
  | .done,_ => []
  | .free t,w => false::representative t w
  | .pivot _ t,w => w.headD false::representative t w.tail

theorem representative_length (p : Plan) (w : Bits) :
    (representative p w).length=p.width := by
  induction p generalizing w <;> simp_all [representative,Plan.width]

def freeSeed : Plan → Bits → Bits
  | .done,_ => []
  | .free t,a => a.headD false::freeSeed t a.tail
  | .pivot _ t,a => freeSeed t a.tail

def pivotSeed : Plan → Bits → Bits
  | .done,_ => []
  | .free t,a => pivotSeed t a.tail
  | .pivot _ t,a => a.headD false::pivotSeed t a.tail

theorem free_seed_length (p : Plan) (a : Bits) :
    (freeSeed p a).length=p.freeCount := by
  induction p generalizing a <;> simp_all [freeSeed,Plan.freeCount]

theorem pivot_seed_length (p : Plan) (a : Bits) :
    (pivotSeed p a).length=pivotCount p := by
  induction p generalizing a <;> simp_all [pivotSeed,pivotCount]

theorem free_seed_run (p : Plan) {v : Bits} (hv : v.length=p.freeCount) :
    freeSeed p (p.run v)=v := by
  induction p generalizing v with
  | done => exact (List.length_eq_zero_iff.mp hv).symm
  | free t ih =>
    cases v with
    | nil => simp [Plan.freeCount] at hv
    | cons b bs =>
      simp only [Plan.freeCount,List.length_cons,Nat.add_right_cancel_iff] at hv
      simp [freeSeed,Plan.run,ih hv]
  | pivot r t ih => exact ih hv

theorem free_seed_rep (p : Plan) (w : Bits) :
    freeSeed p (representative p w)=List.replicate p.freeCount false := by
  induction p generalizing w <;> simp_all [freeSeed,representative,Plan.freeCount,List.replicate_succ]

theorem pivot_seed_rep (p : Plan) {w : Bits} (hw : w.length=pivotCount p) :
    pivotSeed p (representative p w)=w := by
  induction p generalizing w with
  | done => exact (List.length_eq_zero_iff.mp hw).symm
  | free t ih => exact ih hw
  | pivot r t ih =>
    cases w with
    | nil => simp [pivotCount] at hw
    | cons b bs =>
      simp only [pivotCount,List.length_cons,Nat.add_right_cancel_iff] at hw
      simp [pivotSeed,representative,ih hw]

theorem representative_of_zero_free (p : Plan) {a : Bits} (ha : a.length=p.width)
    (hz : freeSeed p a=List.replicate p.freeCount false) :
    representative p (pivotSeed p a)=a := by
  induction p generalizing a with
  | done => exact (List.length_eq_zero_iff.mp ha).symm
  | free t ih =>
    cases a with
    | nil => simp [Plan.width] at ha
    | cons b bs =>
      have h : b=false ∧ freeSeed t bs=List.replicate t.freeCount false := by
        simpa [freeSeed,Plan.freeCount,List.replicate_succ] using hz
      simp [representative,pivotSeed,h.1,ih (by simpa [Plan.width] using ha) h.2]
  | pivot r t ih =>
    cases a with
    | nil => simp [Plan.width] at ha
    | cons b bs =>
      have e : freeSeed t bs=List.replicate t.freeCount false := hz
      simp [representative,pivotSeed,ih (by simpa [Plan.width] using ha) e]

theorem xor_cancel_same {a b : Bits} (h : a.length=b.length) :
    addBits (addBits a b) b=a := by
  induction a generalizing b with
  | nil =>
    have e : b=[] := List.length_eq_zero_iff.mp h.symm
    subst b
    rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have len : xs.length=ys.length := by simpa using h
      cases x <;> cases y <;> simp [addBits,ih len]

theorem xor_self_word (a : Bits) : addBits a a=List.replicate a.length false := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [addBits,List.replicate_succ,ih]

theorem free_seed_xor (p : Plan) {a b : Bits} (ha : a.length=p.width) (hb : b.length=p.width) :
    freeSeed p (addBits a b)=addBits (freeSeed p a) (freeSeed p b) := by
  induction p generalizing a b with
  | done => rfl
  | free t ih =>
    cases a with
    | nil => simp [Plan.width] at ha
    | cons x xs =>
      cases b with
      | nil => simp [Plan.width] at hb
      | cons y ys =>
        simp [freeSeed,addBits,ih (by simpa [Plan.width] using ha) (by simpa [Plan.width] using hb)]
  | pivot r t ih =>
    cases a with
    | nil => simp [Plan.width] at ha
    | cons x xs =>
      cases b with
      | nil => simp [Plan.width] at hb
      | cons y ys => exact ih (by simpa [Plan.width] using ha) (by simpa [Plan.width] using hb)

def quotientRepresentative (p : Plan) (a : Bits) : Bits :=
  addBits a (p.run (freeSeed p a))

def quotientSeed (p : Plan) (a : Bits) : Bits := pivotSeed p (quotientRepresentative p a)

def decodePair (p : Plan) (w v : Bits) : Bits :=
  addBits (representative p w) (p.run v)

theorem decoded_length (p : Plan) (w v : Bits) :
    (decodePair p w v).length=p.width := by
  simp [decodePair,add_bits_length,representative_length,Plan.run_length]

theorem quotient_rep_length (p : Plan) {a : Bits} (ha : a.length=p.width) :
    (quotientRepresentative p a).length=p.width := by
  simp [quotientRepresentative,add_bits_length,Plan.run_length,ha]

theorem quotient_rep_is_rep (p : Plan) {a : Bits} (ha : a.length=p.width) :
    representative p (quotientSeed p a)=quotientRepresentative p a := by
  apply representative_of_zero_free p (quotient_rep_length p ha)
  rw [quotientRepresentative,free_seed_xor p ha (p.run_length _),
    free_seed_run p (free_seed_length p a),xor_self_word,free_seed_length]

theorem decode_pair_inverse (p : Plan) {a : Bits} (ha : a.length=p.width) :
    decodePair p (quotientSeed p a) (freeSeed p a)=a := by
  rw [decodePair,quotient_rep_is_rep p ha,quotientRepresentative]
  exact xor_cancel_same (ha.trans (p.run_length _).symm)

theorem decode_pair_free (p : Plan) (w : Bits) {v : Bits} (hv : v.length=p.freeCount) :
    freeSeed p (decodePair p w v)=v := by
  rw [decodePair,free_seed_xor p (representative_length p w) (p.run_length v),
    free_seed_rep,free_seed_run p hv]
  have e : ∀ a : Bits,addBits (List.replicate a.length false) a=a := by
    intro a
    induction a with
    | nil => rfl
    | cons b bs ih => simp [List.replicate_succ,addBits,ih]
  rw [←hv,e]

theorem decode_pair_pivot (p : Plan) {w v : Bits}
    (hw : w.length=pivotCount p) (hv : v.length=p.freeCount) :
    quotientSeed p (decodePair p w v)=w := by
  unfold quotientSeed quotientRepresentative
  rw [decode_pair_free p w hv]
  change pivotSeed p (addBits (addBits (representative p w) (p.run v)) (p.run v))=w
  rw [xor_cancel_same ((representative_length p w).trans (p.run_length v).symm),pivot_seed_rep p hw]

end PvsNP.CNF.Affine.Fourier
