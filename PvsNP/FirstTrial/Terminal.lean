import PvsNP.FirstTrial.Paths

/-! Transport each forced path to its last one or two table queries. -/
set_option autoImplicit false
namespace PvsNP.FirstTrial
variable {m : Machine}

theorem travel (hm : m.q ≤ 1) (u x y : Bits) (n : Nat) (c : Config m.q)
    (start : c.input=u.length) (path : Travels m (view c) x) :
    ∃ e : Config m.q, e.input=(u++x).length ∧ view e=finish m (view c) x ∧
      m.run ((u++x)++y) [] (x.length+n) c = m.run ((u++x)++y) [] n e := by
  induction x generalizing u c with
  | nil => exact ⟨c,by simpa using start,rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨⟨q,z,j,k,act⟩,rest⟩ := path
    let d := c.advance q z .right j k
    have pos : d.input=(u++[a]).length := by simp [d,Config.advance,Move.apply,start]
    have vd : view d = next m a (view c) := by simp [d,view_advance,next,edit,act]
    rw [← vd] at rest
    obtain ⟨e,pe,ve,run⟩ := ih (u++[a]) d pos rest
    refine ⟨e,by simpa using pe,?_,?_⟩
    · rw [finish,← vd,ve]
    · have rd : load ((u++a::xs)++y) c.input = some a := by
        rw [List.append_assoc,List.cons_append,start,read_next]
      rw [List.length_cons,Nat.succ_add,Machine.run,query hm c _ _ rd,act]
      simpa only [List.append_assoc,List.singleton_append] using run

def Last (m : Machine) (x : Bits) (s : Paper) (b : Bool) : Prop :=
  ∃ c : Config m.q, c.input=x.length ∧ view c=s ∧
    m.run (x++[false]) [] 2 c = some b

theorem last_query (hm : m.q ≤ 1) {x : Bits} (path : Travels m clean x) {b : Bool}
    (h : m.eval (x++[false]) [] (x.length+2) = some b) :
    Last m x (finish m clean x) b := by
  obtain ⟨e,pe,ve,run⟩ := travel hm [] x [false] 2 {state:=m.start} rfl path
  exact ⟨e,pe,ve,run.symm.trans h⟩

theorem halt_at {c : Config m.q} {x : Bits} {a : Symbol} {b : Bool}
    (hm : m.q ≤ 1) (rd : load x c.input = a) (h : m.run x [] 1 c = some b) :
    entry m a (view c).top = .halt b := by
  rw [Machine.run,query hm c _ _ rd] at h
  split at h
  · simp_all
  · simp [Machine.run] at h

theorem reject_end (hm : m.q ≤ 1) {x : Bits} (path : Travels m clean x)
    (h : m.eval x [] (x.length+1) = some false) : EndAt m (finish m clean x).top false := by
  obtain ⟨e,pe,ve,run⟩ := travel hm [] x [] 1 {state:=m.start} rfl path
  simp only [List.nil_append,List.append_nil] at pe run
  rw [show finish m clean x = view e from ve.symm]
  apply halt_at hm (x:=x) _ (run.symm.trans h)
  rw [pe]
  simp [load]

theorem Last.right {x : Bits} {b : Bool} (hm : m.q ≤ 1)
    (h : Last m x (finish m clean x) b) (go : Right m false (finish m clean x).top) :
    EndAt m (next m false (finish m clean x)).top b := by
  obtain ⟨c,pc,vc,r⟩ := h
  obtain ⟨q,z,j,k,act⟩ := go
  have rd : load (x++[false]) c.input = some false := by rw [pc]; exact read_next _ [] _
  rw [Machine.run,query hm c _ _ rd,vc,act] at r
  let d := c.advance q z .right j k
  have pos : d.input = (x++[false]).length := by simp [d,Config.advance,Move.apply,pc]
  have vd : (view d).top = (next m false (finish m clean x)).top := by
    rw [show d=c.advance q z .right j k from rfl,view_advance,vc]
    simp only [next,edit,act,paint]
  rw [← vd]
  apply halt_at hm (x:=x++[false]) _ r
  rw [pos]
  simp [load]

theorem Last.no_halt {x : Bits} {s : Paper} (h : Last m x s false) (hm : m.q ≤ 1) :
    entry m (some false) s.top ≠ .halt true := by
  obtain ⟨c,pc,vc,r⟩ := h
  have rd : load (x++[false]) c.input = some false := by rw [pc]; exact read_next _ [] _
  intro bad
  rw [Machine.run,query hm c _ _ rd,vc,bad] at r
  cases r

/-- If all blank queries reject and every other zero query is known to
    take a step, a two-query acceptance must halt on the first query.
    A left move sees the preceding zero and a stay sees the same zero. -/
theorem Last.immediate {x : Bits} {s : Paper} (h : Last m x s true) (hm : m.q ≤ 1)
    (adj : load (x++[false]) ((x.length:Int)-1) = some false)
    (end' : ∀ w, EndAt m w false) (others : ∀ w, Right m false w ∨ w=s.top) :
    entry m (some false) s.top = .halt true := by
  obtain ⟨c,pc,vc,r⟩ := h
  have rd : load (x++[false]) c.input = some false := by rw [pc]; exact read_next _ [] _
  rw [Machine.run,query hm c _ _ rd,vc] at r
  cases act : entry m (some false) s.top with
  | halt b => rw [act] at r; cases r; rfl
  | step q z i j k =>
    rw [act] at r
    let d := c.advance q z i j k
    have zero (w : Symbol) : entry m (some false) w ≠ .halt true := by
      rcases others w with ⟨_,_,_,_,e⟩ | hw
      · rw [e]; intro e; cases e
      · rw [hw,act]; intro e; cases e
    have seen : load (x++[false]) d.input = some false ∨ load (x++[false]) d.input = none := by
      change load _ (i.apply c.input) = _ ∨ load _ (i.apply c.input) = _
      cases i with
      | left => exact .inl (by rw [Move.apply,pc,adj])
      | stay => exact .inl rd
      | right =>
        right
        rw [Move.apply,pc,show (x.length:Int)+1=((x++[false]).length:Int) by simp]
        simp [load]
    rcases seen with a | a
    · exact False.elim (zero _ (halt_at hm a r))
    · have bad := (end' (view d).top).symm.trans (halt_at hm a r)
      cases bad

end PvsNP.FirstTrial
