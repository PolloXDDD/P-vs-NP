import PvsNP.AffineTripleInference

/-! A shared implied row is a different compression from ranked
intersections. On its opposite half there are no forbidden events;
only the remaining half needs a general exact solver. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Triple

def hubRow (es : Events) : Option Row :=
  match es with
  | [] => none
  | s::rest => s.basis.find? fun r => !constantForm r && rest.all (fun t => impliedRow t r)

theorem hub_info {n : Nat} {es : Events} {r : Row}
    (he : Valid n es) (e : hubRow es=some r) :
    r.1.length≤n ∧ ∀ a : Bits,a.length=n → hit es a=true → rowTest r a=true := by
  cases es with
  | nil => contradiction
  | cons s es =>
    change s.basis.find? (fun r => !constantForm r && es.all (fun t => impliedRow t r))=some r at e
    have mem := List.mem_of_find?_eq_some e
    have cond := List.find?_some e
    obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp cond
    refine ⟨(he s (by simp)).1 r mem,?_⟩
    intro a len yes
    obtain ⟨t,hm,test⟩ := List.any_eq_true.mp yes
    have model := (system_test_exact t.basis a).mp test
    have hold : Holds r a := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact model r mem
      · exact implied_row_sound (he t (by simp [hm])) len model (List.all_eq_true.mp h t hm)
    exact beq_iff_eq.mpr hold

theorem cons_bounded {n : Nat} {rs : System} {r : Row}
    (hr : r.1.length≤n) (hs : Bounded n rs) : Bounded n (r::rs) := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact hr
  · exact hs q h

theorem cons_test (r : Row) (rs : System) (a : Bits) :
    systemTest (r::rs) a=(rowTest r a && systemTest rs a) := by
  simp [systemTest]

theorem count_split {n : Nat} {r : Row} {rs : System} {f : FormCNF}
    (hr : r.1.length≤n) (hs : Bounded n rs) (hf : FormBounded n f) :
    countForms n rs f=countForms n (r::rs) f+countForms n (complementRow r::rs) f := by
  rw [count_forms_exact hs hf,count_forms_exact (cons_bounded hr hs) hf,
    count_forms_exact (cons_bounded (show (complementRow r).1.length≤n from hr) hs) hf]
  change card n (fun a => systemTest rs a && testForms f a)=
    card n (fun a => systemTest (r::rs) a && testForms f a)+
    card n (fun a => systemTest (complementRow r::rs) a && testForms f a)
  rw [card_partition n (fun a => systemTest rs a && testForms f a) (rowTest r)]
  congr 1 <;> (apply card_congr; intro a len; rw [cons_test])
  · cases systemTest rs a <;> cases testForms f a <;> cases rowTest r a <;> rfl
  · rw [complement_row_test]
    cases systemTest rs a <;> cases testForms f a <;> cases rowTest r a <;> rfl

theorem hub_other_half {n : Nat} {r : Row} {rs : System} {f : FormCNF}
    (hs : Bounded n rs) (hf : FormBounded n f)
    (e : hubRow (events n f)=some r) :
    countForms n (complementRow r::rs) f=modelCount n (complementRow r::rs) := by
  obtain ⟨hr,h⟩ := hub_info (events_valid hf) e
  have hb := cons_bounded (show (complementRow r).1.length≤n from hr) hs
  rw [count_forms_exact hb hf,model_count_exact hb]
  apply congrArg List.length
  unfold accepted
  apply List.filter_congr
  intro a ha
  have len := ParityProjection.word_length ha
  rw [cons_test,complement_row_test]
  cases er : rowTest r a
  · have no : hit (events n f) a=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have q := h a len yes
      rw [er] at q
      contradiction
    rw [events_exact hf len] at no
    cases ef : testForms f a <;> simp_all
  · rfl

def hubCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  match hubRow (events n f) with
  | none => tripleCount n rs f
  | some r => (↑(modelCount n (complementRow r::rs)):Int)+tripleCount n (r::rs) f

theorem hub_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hs : Bounded n rs) (hf : FormBounded n f) :
    hubCount n rs f=Int.ofNat (countForms n rs f) := by
  unfold hubCount
  cases e : hubRow (events n f) with
  | none => exact triple_count_exact hs hf
  | some r =>
    have hr := (hub_info (events_valid hf) e).1
    change (↑(modelCount n (complementRow r::rs)):Int)+tripleCount n (r::rs) f=Int.ofNat (countForms n rs f)
    rw [triple_count_exact (cons_bounded hr hs) hf,
      count_split hr hs hf,hub_other_half hs hf e]
    change (↑(modelCount n (complementRow r::rs)):Int)+↑(countForms n (r::rs) f)=
      ↑(countForms n (r::rs) f+modelCount n (complementRow r::rs))
    rw [Int.natCast_add,Int.add_comm]

end PvsNP.CNF.Affine.Union.Triple
