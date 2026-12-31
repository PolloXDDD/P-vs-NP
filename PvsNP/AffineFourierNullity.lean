import PvsNP.AffineFourierRoot

/-! Exact dimensions of spectral interfaces, proved by finite
character orthogonality instead of an assumed rank identity. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator total total_add total_mul total_congr total_list_sum indicator_and)
open ParityProjection (words)

theorem key_words_perm {n : Nat} {s : Space} (hs : s.Valid n) :
    ((words s.key.free).map s.key.run).Perm (models n s) := by
  have e := hs.2
  unfold canonical at e
  cases ep : buildPlan n s.basis with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    have eq : (words s.key.free).map s.key.run=solutionWords p := by
      rw [←e]
      change (words p.freeCount).map (signature p).run=(words p.freeCount).map p.run
      apply List.map_congr_left
      intro w hw
      exact signature_run p w (ParityProjection.word_length hw)
    rw [eq]
    apply (List.perm_ext_iff_of_nodup (solution_words_nodup p) (models_nodup n s)).mpr
    intro a
    rw [solution_words_exact hs.1 ep,mem_models]

theorem filtered_sum (xs : List Bits) (b : Bits → Bool) (f : Bits → Int) :
    (xs.map (fun a => indicator (b a)*f a)).sum=((xs.filter b).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    cases e : b a <;> simp [indicator,e]

theorem int_sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h k ih1 ih2 => exact ih1.trans ih2

theorem kernel_seed_sum {n : Nat} {s : Space} (hs : s.Valid n) (f : Bits → Int) :
    total n (fun a => indicator (systemTest s.basis a)*f a)=
      total s.key.free (fun w => f (s.key.run w)) := by
  rw [total_list_sum,filtered_sum,total_list_sum]
  change ((models n s).map f).sum=_
  have h := int_sum_perm ((key_words_perm hs).map f)
  simpa [List.map_map,Function.comp_def] using h.symm

theorem row_char_total {n : Nat} {s : Space} (hs : s.Valid n) (r : Row) :
    total s.key.free (fun w => phase (evalForm (rowForm s r) w))=
      if constantForm (rowForm s r) then phase (rowForm s r).2*(2:Int)^s.key.free else 0 := by
  let t := rowForm s r
  have len := pad_length (row_form_bound hs r)
  have eq : (fun w => phase (evalForm t w))=
      fun w => phase t.2*chi (pad s.key.free t.1) w := by
    funext w
    simp [evalForm,chi,phase_xor,pad,dot_append_zeros]
  change total s.key.free (fun w => phase (evalForm t w))=_
  rw [eq,total_mul,chi_total len]
  have ze : pad s.key.free t.1=List.replicate s.key.free false ↔ constantForm t=true := by
    constructor
    · intro h
      have q := congrArg (fun l : Bits => l.all (fun b => !b)) h
      simpa [pad,List.all_append,constantForm] using q
    · intro h
      have q : padRow s.key.free t=(List.replicate s.key.free false,t.2) := by
        apply row_extensional len (by simp)
        intro w wl
        rw [pad_eval,constant_form_eval h]
        simp [evalForm,zero_replicate_dot]
      exact congrArg Prod.fst q
  change phase t.2*(if pad s.key.free t.1=List.replicate s.key.free false then (2:Int)^s.key.free else 0)=_
  simp only [ze]
  change _=if constantForm t=true then phase t.2*(2:Int)^s.key.free else 0
  cases constantForm t <;> simp

theorem kernel_character {n : Nat} {s : Space} (hs : s.Valid n)
    (hz : Model s.basis (List.replicate n false)) (mask : Bits) :
    total n (fun a => indicator (systemTest s.basis a)*chi mask a)=
      if impliedRow s (mask,false) then (2:Int)^s.key.free else 0 := by
  rw [kernel_seed_sum hs]
  have eq : (fun w => chi mask (s.key.run w))=
      fun w => phase (evalForm (rowForm s (mask,false)) w) := by
    funext w
    rw [row_form_eval,chi]
  rw [eq,row_char_total hs]
  cases e : constantForm (rowForm s (mask,false)) with
  | false => simp [impliedRow,e]
  | true =>
    obtain ⟨w,wl,h⟩ := space_covers hs (by simp : (List.replicate n false).length=n) hz
    have q := row_form_eval s (mask,false) w
    rw [constant_form_eval e,h,dot_right_zero] at q
    simp [impliedRow,e,q,phase]

end PvsNP.CNF.Affine.Fourier
