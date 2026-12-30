import PvsNP.FirstTrial.Terminal

/-!
Ten short inputs refute every one-state table at the n+1 clock.
The two positive words and the eight negative ones are independent of
the machine. The finite mark calculation is used only via conflict_marks.
-/
set_option autoImplicit false
namespace PvsNP.FirstTrial
variable {m : Machine}

def stem (b : Bool) : Bits := [true,b,false,false]

/-- Two positive words, their six proper prefixes of lengths two to
    four, plus 01 and 00100. -/
structure Required (m : Machine) : Prop where
  yes : ∀ b, m.eval (stem b ++ [false]) [] 6 = some true
  two : ∀ b, m.eval [true,b] [] 3 = some false
  three : ∀ b, m.eval [true,b,false] [] 4 = some false
  four : ∀ b, m.eval (stem b) [] 5 = some false
  short : m.eval [false,true] [] 3 = some false
  other : m.eval [false,false,true,false,false] [] 6 = some false

def sample (m : Machine) : Marks :=
  let p := next m false clean
  let r := next m false p
  let blank := edit m true none
  let t := paint r blank
  ⟨(finish m clean [true]).top,
    (finish m clean [true,false]).top,
    (finish m clean [true,false,false]).top,
    (finish m clean (stem false)).top,
    (next m false (finish m clean (stem false))).top,
    (finish m clean [true,true]).top,
    (finish m clean [true,true,false]).top,
    (finish m clean (stem true)).top,
    (next m false (finish m clean (stem true))).top,
    p.top,(paint p blank).top,r.top,t.top,(next m false t).top⟩

theorem sample_conflict (m : Machine) : conflict (sample m) = true := by
  let a := paint clean (edit m true none)
  have hc := conflict_marks (edit m false) (edit m true none) (edit m true a.top)
  have e : (if a.top = none then edit m true none else edit m true a.top) =
      edit m true a.top := by split <;> simp_all only
  unfold marks at hc
  dsimp only at hc
  rw [e] at hc
  exact hc

theorem all_of_check {p : Symbol → Bool} (h : allSymbols p = true) (s : Symbol) :
    p s = true := by
  simp only [allSymbols,Bool.and_eq_true] at h
  rcases s with _ | (_ | _)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

namespace Required

variable (h : Required m) (hm : m.q ≤ 1)
include h hm

theorem route (b : Bool) : Travels m clean (stem b) :=
  forced_path hm (stem b) [false] (h.four b) (h.yes b)

theorem advance {s : Symbol} (go : forced (sample m) s = true) : Right m false s := by
  obtain ⟨_,a,b,c,_⟩ := h.route hm false
  obtain ⟨_,_,u,v,_⟩ := h.route hm true
  simp only [forced,Bool.or_eq_true,beq_iff_eq] at go
  rcases go with (((rfl | rfl) | rfl) | rfl) | rfl
  · exact a
  · exact b
  · exact c
  · exact u
  · exact v

theorem blank {s : Symbol} (stop : rejects (sample m) s = true) : EndAt m s false := by
  have two (b : Bool) : EndAt m (finish m clean [true,b]).top false := by
    obtain ⟨a,u,_⟩ := h.route hm b
    exact reject_end hm (x:=[true,b]) ⟨a,u,True.intro⟩ (h.two b)
  have three (b : Bool) : EndAt m (finish m clean [true,b,false]).top false := by
    obtain ⟨a,u,v,_⟩ := h.route hm b
    exact reject_end hm (x:=[true,b,false]) ⟨a,u,v,True.intro⟩ (h.three b)
  have four (b : Bool) := reject_end hm (h.route hm b) (h.four b)
  simp only [rejects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at stop
  rcases stop with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨⟨go,none'⟩,rfl⟩
  · exact two false
  · exact three false
  · exact four false
  · exact two true
  · exact three true
  · exact four true
  · have e : (next m false clean).top = none := none'
    have start : Right m true none := (h.route hm false).1
    have path : Travels m clean [false,true] :=
      ⟨h.advance hm go,by rw [e]; exact start,True.intro⟩
    have result := reject_end hm path h.short
    change EndAt m (paint (next m false clean) (edit m true (next m false clean).top)).top false
      at result
    rw [e] at result
    exact result

theorem cannot (b : Bool) (go : forced (sample m) (finish m clean (stem b)).top = true)
    (end' : rejects (sample m) (next m false (finish m clean (stem b))).top = true) : False := by
  have yes := (last_query hm (h.route hm b) (h.yes b)).right hm (h.advance hm go)
  have bad := (h.blank hm end').symm.trans yes
  cases bad

theorem impossible : False := by
  have conflict' := sample_conflict m
  simp only [conflict,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at conflict'
  rcases conflict' with (⟨a,b⟩ | ⟨a,b⟩) | ⟨⟨⟨⟨⟨⟨go,twice⟩,empty⟩,again⟩,same⟩,all⟩,rest⟩
  · exact h.cannot hm false a b
  · exact h.cannot hm true a b
  · have tails (w : Symbol) : Right m false w ∨ w=(sample m).d := by
      have r := all_of_check rest w
      simp only [Bool.or_eq_true,beq_iff_eq] at r
      exact r.imp (h.advance hm) id
    have win := (last_query hm (h.route hm false) (h.yes false)).immediate hm rfl
      (fun s => h.blank hm (all_of_check all s)) tails
    let p := next m false (next m false clean)
    have e : p.top = none := empty
    have t : next m true p = paint p (edit m true none) := by rw [next,e]
    have a : Right m true none := (h.route hm false).1
    have travel : Travels m clean [false,false,true,false] := by
      refine ⟨h.advance hm go,h.advance hm twice,?_,?_,True.intro⟩
      · change Right m true p.top
        rw [e]; exact a
      · change Right m false (next m true p).top
        rw [t]; exact h.advance hm again
    have no := (last_query hm travel h.other).no_halt hm
    change entry m (some false) (next m false (next m true p)).top ≠ .halt true at no
    rw [t] at no
    apply no
    change entry m (some false) (sample m).four = .halt true
    rw [same]
    exact win

end Required
end PvsNP.FirstTrial
