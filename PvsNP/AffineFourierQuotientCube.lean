import PvsNP.AffineFourierQuotientPlan

/-! A finite cube bijection certifies the multiplicity of each
representative. The executable quotient only computes the plan
and filters masks; the enumerated cube is used solely in proofs. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def pairCube (p : Plan) (ws : List Bits) : List Bits :=
  ws.flatMap fun w => (words p.freeCount).map (decodePair p w)

theorem decode_injective {p : Plan} {w v x y : Bits}
    (hw : w.length=pivotCount p) (hx : x.length=pivotCount p)
    (hv : v.length=p.freeCount) (hy : y.length=p.freeCount)
    (e : decodePair p w v=decodePair p x y) : w=x ∧ v=y := by
  constructor
  · rw [←decode_pair_pivot p hw hv,e,decode_pair_pivot p hx hy]
  · rw [←decode_pair_free p w hv,e,decode_pair_free p x hy]

theorem pair_cube_nodup (p : Plan) (ws : List Bits) (nd : ws.Nodup)
    (fit : ∀ w∈ws,w.length=pivotCount p) : (pairCube p ws).Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
    obtain ⟨no,hn⟩ := List.nodup_cons.mp nd
    have hw := fit w (by simp)
    have ft : ∀ x∈ws,x.length=pivotCount p := fun x hx => fit x (by simp [hx])
    change ((words p.freeCount).map (decodePair p w)++pairCube p ws).Nodup
    rw [List.nodup_append]
    refine ⟨?_,ih hn ft,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply (ParityProjection.words_nodup p.freeCount).imp_of_mem
      intro v y hv hy ne e
      exact ne (decode_injective hw hw (ParityProjection.word_length hv) (ParityProjection.word_length hy) e).2
    · intro a ha b hb eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      have e := (decode_injective hw (ft x hx) (ParityProjection.word_length hv)
        (ParityProjection.word_length hy) eq).1
      exact no (e.symm ▸ hx)

theorem pair_cube_perm (p : Plan) :
    (pairCube p (words (pivotCount p))).Perm (words p.width) := by
  apply (List.perm_ext_iff_of_nodup
    (pair_cube_nodup p _ (ParityProjection.words_nodup _) (fun _ h => ParityProjection.word_length h))
    (ParityProjection.words_nodup _)).mpr
  intro a
  constructor
  · intro h
    obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    rw [←decoded_length p w v]
    exact InterfaceTable.mem_words _
  · intro h
    have ha := ParityProjection.word_length h
    have wp : quotientSeed p a∈words (pivotCount p) := by
      rw [←pivot_seed_length p (quotientRepresentative p a)]
      exact InterfaceTable.mem_words _
    have wf : freeSeed p a∈words p.freeCount := by
      rw [←free_seed_length p a]
      exact InterfaceTable.mem_words _
    exact List.mem_flatMap.mpr ⟨_,wp,List.mem_map.mpr ⟨_,wf,decode_pair_inverse p ha⟩⟩

def projectMask : Plan → Bits → Bits
  | .done,_ => []
  | .free t,s => projectMask t s.tail
  | .pivot _ t,s => s.headD false::projectMask t s.tail

theorem project_mask_length (p : Plan) (s : Bits) :
    (projectMask p s).length=pivotCount p := by
  induction p generalizing s <;> simp_all [projectMask,pivotCount]

theorem project_dot (p : Plan) (s w : Bits) :
    dot (projectMask p s) w=dot s (representative p w) := by
  induction p generalizing s w with
  | done => cases s <;> cases w <;> rfl
  | free t ih => simp [projectMask,representative,dot_cons,ih]
  | pivot r t ih =>
    cases w with
    | nil =>
      -- The theorem is only needed on pivot words; a missing bit is
      -- interpreted by padding, so both sides evaluate to zero.
      have z : ∀ t : Plan, representative t []=List.replicate t.width false := by
        intro t
        induction t with
        | done => rfl
        | free t it => simp [representative,Plan.width,List.replicate_succ,it]
        | pivot r t it => simp [representative,Plan.width,List.replicate_succ,it]
      rw [z]
      rw [dot_right_zero]
      cases projectMask (Plan.pivot r t) s <;> rfl
    | cons b bs => simp [projectMask,representative,dot_cons,ih]

def projectLiteral (p : Plan) (l : FormLiteral) : FormLiteral :=
  ((projectMask p l.1.1,l.1.2),l.2)

def quotientFormula (p : Plan) (f : FormCNF) : FormCNF :=
  f.map fun c => c.map (projectLiteral p)

theorem quotient_test (p : Plan) (f : FormCNF) (w : Bits) :
    testForms (quotientFormula p f) w=testForms f (representative p w) := by
  simp [quotientFormula,projectLiteral,testForms,List.all_map,List.any_map,Function.comp_def,
    evalForm,project_dot]

theorem quotient_bound (p : Plan) (f : FormCNF) :
    FormBounded (pivotCount p) (quotientFormula p f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact Nat.le_of_eq (project_mask_length p u.1.1)

theorem quotient_degree (p : Plan) (f : FormCNF) :
    degree (quotientFormula p f)=degree f := by
  simp [degree,quotientFormula,List.map_map,Function.comp_def]

theorem kernel_test_invariant {f : FormCNF} {k : Bits} (hk : Model (homogeneous f) k) (a : Bits) :
    testForms f (addBits a k)=testForms f a := by
  have eq : ∀ c∈f,∀ l∈c,evalForm l.1 (addBits a k)=evalForm l.1 a := by
    intro c hc l hl
    have h := homogeneous_model hk c hc l hl
    simp only [evalForm]
    rw [dot_symm l.1.1 (addBits a k),dot_add,dot_symm a l.1.1,dot_symm k l.1.1,h]
    simp
  apply Bool.eq_iff_iff.mpr
  simp only [testForms,List.all_eq_true]
  constructor <;> intro h c hc <;> apply List.any_eq_true.mpr
  · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (h c hc)
    exact ⟨l,hl,eq c hc l hl ▸ yes⟩
  · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (h c hc)
    exact ⟨l,hl,(eq c hc l hl).symm ▸ yes⟩

end PvsNP.CNF.Affine.Fourier
