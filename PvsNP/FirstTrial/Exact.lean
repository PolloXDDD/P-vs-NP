import PvsNP.FirstTrial.Conflict
import PvsNP.CNFTrial

/-!
The first nonempty resource pool has exact threshold five. It is enough
to use ten fixed inputs. Below that threshold a constant rejector fits
the whole tested length range, which excludes the empty string.
-/
set_option autoImplicit false
namespace PvsNP.FirstTrial
open CNF

theorem short_positive {x : Bits} (pos : 0 < x.length) (h : LanguageOfCNF x) :
    x.head? = some true ∧ 5 ≤ x.length := by
  obtain ⟨F,rfl,sat⟩ := (language_exact x).mp h
  cases F with
  | nil => simp [formulaCode] at pos
  | cons c F =>
    cases c with
    | nil =>
      obtain ⟨a,ha⟩ := sat
      obtain ⟨l,hl,_⟩ := ha [] List.mem_cons_self
      simp at hl
    | cons l c =>
      refine ⟨rfl,?_⟩
      simp only [formulaCode,List.flatMap_cons,List.length_append,clauseCode,literal_length,
        List.length_cons,List.length_nil]
      omega

theorem positive (b : Bool) : LanguageOfCNF (stem b ++ [false]) := by
  change LanguageOfCNF (formulaCode [[⟨0,b⟩]])
  rw [language_iff_sat]
  refine ⟨fun _ => b,fun c hc => ?_⟩
  rw [List.mem_singleton.mp hc]
  exact ⟨_,List.mem_cons_self,rfl⟩

def samples : List Bits :=
  [[true,false,false,false,false],[true,true,false,false,false],
   [true,false],[true,true],[true,false,false],[true,true,false],
   [true,false,false,false],[true,true,false,false],
   [false,true],[false,false,true,false,false]]

theorem sample_range (x : Bits) (hx : x ∈ samples) : 1 < x.length ∧ x.length ≤ 5 :=
  List.all_eq_true.mp (show samples.all (fun y => decide (1 < y.length ∧ y.length ≤ 5)) = true
    by decide) x hx |> of_decide_eq_true

theorem samples_force {m : Machine} (h : ∀ x ∈ samples, CorrectAt m (budget 1) LanguageOfCNF x) :
    Required m := by
  have reject (x : Bits) (hx : x ∈ samples)
      (neg : x.head? ≠ some true ∨ x.length < 5) : m.eval x [] (x.length+1) = some false := by
    obtain ⟨b,r,eq⟩ := h x hx
    have bad : b ≠ true := by
      intro yes
      have p := short_positive (Nat.lt_trans (by decide) (sample_range x hx).1) (eq.mpr yes)
      exact neg.elim (fun ne => ne p.1) (fun lt => Nat.not_le_of_lt lt p.2)
    have ans : b=false := by cases b <;> first | rfl | exact False.elim (bad rfl)
    simpa only [budget,Bound.atSize,Nat.pow_one,Nat.one_mul,ans] using r
  constructor
  · intro b
    obtain ⟨v,r,eq⟩ := h (stem b ++ [false]) (by cases b <;> decide)
    rw [eq.mp (positive b)] at r
    exact r
  · intro b; exact reject [true,b] (by cases b <;> decide) (.inr (by simp))
  · intro b; exact reject [true,b,false] (by cases b <;> decide) (.inr (by simp))
  · intro b; exact reject (stem b) (by cases b <;> decide) (.inr (by simp [stem]))
  · exact reject [false,true] (by decide) (.inr (by decide))
  · exact reject [false,false,true,false,false] (by decide) (.inl (by decide))

theorem obstruction : Misses LanguageOfCNF 1 (budget 1) samples := by
  intro m hm
  apply Classical.byContradiction
  intro no
  exact (samples_force (m:=m) (fun x hx => Classical.byContradiction fun bad =>
    no ⟨x,hx,bad⟩)).impossible hm

theorem five : CNFTrial 1 5 := by
  intro m hm
  obtain ⟨x,hx,miss⟩ := obstruction m ((Control.mem_pool _ _).mp hm)
  have bounds := sample_range x hx
  exact ⟨x,(Prefix.mem_words _ _).mpr bounds.2,bounds.1,by rw [project_cnf]; exact miss⟩

def rejectAll : Machine := ⟨1,0,fun _ _ _ _ => .halt false⟩

theorem below {t : Nat} (h : t < 5) : ¬ CNFTrial 1 t := by
  intro good
  obtain ⟨x,hx,long,bad⟩ := good rejectAll ((Control.mem_pool _ _).mpr (Nat.le_refl _))
  have len := (Prefix.mem_words _ _).mp hx
  rw [project_cnf] at bad
  apply bad
  refine ⟨false,?_,?_⟩
  · rw [budget,Bound.atSize,Nat.pow_one,Nat.one_mul]
    rfl
  · constructor
    · intro hx'
      have := (short_positive (by omega) hx').2
      omega
    · intro e; cases e

theorem first_threshold (t : Nat) : CNFTrial 1 t ↔ 5 ≤ t :=
  ⟨fun h => Nat.le_of_not_gt fun lt => below lt h,cnfTrial_up five⟩

theorem zero_level (t : Nat) : CNFTrial 0 t := by
  intro m hm
  have lo := m.start.isLt
  have hi := (Control.mem_pool _ _).mp hm
  omega

end PvsNP.FirstTrial
