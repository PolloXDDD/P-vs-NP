import PvsNP.AffinePairCoverage

/-! Conditional-expectation witness construction. A strictly positive
difference between base size and forbidden mass is preserved by one
of two affine halves. The executable loop never enumerates assignments. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open ParityProjection (words)

theorem card_partition (n : Nat) (f g : Bits → Bool) :
    card n f=card n (fun a => f a && g a)+card n (fun a => f a && !g a) := by
  have hp := partition_count ((words n).filter f) g
  simpa only [card,List.filter_filter,Bool.and_comm] using hp.symm

theorem singleton_system_test (r : Row) (a : Bits) :
    systemTest [r] a=rowTest r a := by simp [systemTest]

theorem size_cut {n : Nat} {s : Space} {r : Row}
    (hs : s.Valid n) (hr : r.1.length≤n) :
    2^s.key.free=size (intersect n s [r])+size (intersect n s [complementRow r]) := by
  rw [intersection_size hs (singleton_bounded hr),intersection_size hs (complement_bounded hr)]
  simp only [singleton_system_test,complement_row_test]
  rw [←show card n (systemTest s.basis)=2^s.key.free from models_length hs]
  exact card_partition n (systemTest s.basis) (rowTest r)

def cutEvents (n : Nat) (r : Row) (es : Events) : Events :=
  es.filterMap fun s => intersect n s [r]

theorem cut_events_valid {n : Nat} {r : Row} {es : Events}
    (hr : r.1.length≤n) (he : Valid n es) : Valid n (cutEvents n r es) := by
  intro t ht
  obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp ht
  exact intersect_valid (he s hs) (singleton_bounded hr) e

theorem cut_events_length (n : Nat) (r : Row) (es : Events) :
    (cutEvents n r es).length≤es.length := List.length_filterMap_le _ _

theorem cut_events_mass (n : Nat) (r : Row) (es : Events) :
    mass (cutEvents n r es)=(es.map fun s => size (intersect n s [r])).sum := by
  induction es with
  | nil => rfl
  | cons s es ih =>
    unfold cutEvents
    rw [List.filterMap_cons]
    cases e : intersect n s [r] with
    | none =>
      change mass (cutEvents n r es)=size (intersect n s [r])+(es.map fun s => size (intersect n s [r])).sum
      rw [e]
      simpa [size] using ih
    | some t =>
      change 2^t.key.free+mass (cutEvents n r es)=
        size (intersect n s [r])+(es.map fun s => size (intersect n s [r])).sum
      rw [e,ih]
      rfl

theorem split_mass {n : Nat} {r : Row} {es : Events}
    (hr : r.1.length≤n) (he : Valid n es) :
    mass es=mass (cutEvents n r es)+mass (cutEvents n (complementRow r) es) := by
  simp only [cut_events_mass]
  induction es with
  | nil => rfl
  | cons s es ih =>
    have a := size_cut (he s (by simp)) hr
    have b := ih (fun t ht => he t (by simp [ht]))
    change 2^s.key.free+mass es=
      size (intersect n s [r])+(es.map fun s => size (intersect n s [r])).sum+
      (size (intersect n s [complementRow r])+(es.map fun s => size (intersect n s [complementRow r])).sum)
    omega

theorem cut_hit {n : Nat} {r : Row} {es : Events} {a : Bits}
    (hr : r.1.length≤n) (he : Valid n es) (len : a.length=n) :
    hit (cutEvents n r es) a=(hit es a && rowTest r a) := by
  induction es with
  | nil => rfl
  | cons s es ih =>
    have ex := intersect_exact (he s (by simp)) (singleton_bounded hr) len
    rw [singleton_system_test] at ex
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    unfold cutEvents
    rw [List.filterMap_cons]
    cases e : intersect n s [r] with
    | none =>
      rw [e] at ex
      change false=(systemTest s.basis a && rowTest r a) at ex
      change hit (cutEvents n r es) a=((systemTest s.basis a || hit es a) && rowTest r a)
      rw [ih ht]
      cases a1 : systemTest s.basis a <;> cases a2 : hit es a <;> cases a3 : rowTest r a <;> simp [a1,a3] at ex ⊢
    | some t =>
      rw [e] at ex
      change systemTest t.basis a=(systemTest s.basis a && rowTest r a) at ex
      change (systemTest t.basis a || hit (cutEvents n r es) a)=
        ((systemTest s.basis a || hit es a) && rowTest r a)
      rw [ex,ih ht]
      cases systemTest s.basis a <;> cases hit es a <;> cases rowTest r a <;> rfl

/-- Find a separating unit vector directly from two different words.
It has a true coefficient at their first differing coordinate. -/
def separator : Bits → Bits → Option Bits
  | b::bs,c::cs =>
    if b==c then (separator bs cs).map (false::·)
    else some [true]
  | _,_ => none

theorem separator_exists {a b : Bits} (len : a.length=b.length) (ne : a≠b) :
    ∃ r,separator a b=some r ∧ r.length≤a.length ∧ dot r a≠dot r b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => contradiction
    | cons c cs => simp at len
  | cons a as ih =>
    cases b with
    | nil => simp at len
    | cons b bs =>
      by_cases e : a=b
      · subst b
        have nt : as≠bs := fun e => ne (by rw [e])
        obtain ⟨r,er,lr,dr⟩ := ih (by simpa using len) nt
        refine ⟨false::r,by simp [separator,er],by simp; omega,?_⟩
        simpa [dot] using dr
      · refine ⟨[true],by simp [separator,e],by simp,?_⟩
        simpa [dot] using e

theorem key_injective {n : Nat} {s : Space} (h : s.Valid n) {u v : Bits}
    (hu : u.length=s.key.free) (hv : v.length=s.key.free)
    (e : s.key.run u=s.key.run v) : u=v := by
  have eq := h.2
  unfold canonical at eq
  cases ep : buildPlan n s.basis with
  | none => simp [ep] at eq
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at eq
    have ul : u.length=p.freeCount := hu.trans (congrArg Key.free eq).symm
    have vl : v.length=p.freeCount := hv.trans (congrArg Key.free eq).symm
    rw [←eq,signature_run p u ul,signature_run p v vl] at e
    exact Plan.run_injective ul vl e

def splitRow (p : Space) : Option Row :=
  let d := p.key.free
  (separator (p.key.run (List.replicate d false))
    (p.key.run (true::List.replicate (d-1) false))).map fun mask => (mask,false)

theorem split_row_exists {n : Nat} {p : Space} (hp : p.Valid n) (pos : 0<p.key.free) :
    ∃ r s t,splitRow p=some r ∧ r.1.length≤n ∧
      intersect n p [r]=some s ∧ intersect n p [complementRow r]=some t := by
  let u := List.replicate p.key.free false
  let v := true::List.replicate (p.key.free-1) false
  have ul : u.length=p.key.free := by simp [u]
  have vl : v.length=p.key.free := by simp [v]; omega
  have ne : u≠v := by
    intro e
    have h := congrArg (fun a : Bits => a.headD false) e
    obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (show p.key.free≠0 by omega)
    simp [u,v,ek,List.replicate_succ] at h
  have une : p.key.run u≠p.key.run v := fun e => ne (key_injective hp ul vl e)
  obtain ⟨lu,mu⟩ := key_run_model hp u ul
  obtain ⟨lv,mv⟩ := key_run_model hp v vl
  obtain ⟨mask,em,ml,dm⟩ := separator_exists (lu.trans lv.symm) une
  let r : Row := (mask,false)
  have bl : r.1.length≤n := by simpa [r,lu] using ml
  have split : splitRow p=some r := by simp [splitRow,u,v,em,r]
  cases eu : dot mask (p.key.run u) <;> cases ev : dot mask (p.key.run v)
  · exact False.elim (dm (eu.trans ev.symm))
  · have r0 : Holds r (p.key.run u) := eu
    have r1 : Holds (complementRow r) (p.key.run v) := ev
    obtain ⟨s,es,_⟩ := intersect_model_exact hp (singleton_bounded bl) lu mu (singleton_model r0)
    obtain ⟨t,et,_⟩ := intersect_model_exact hp (complement_bounded bl) lv mv (singleton_model r1)
    exact ⟨r,s,t,split,bl,es,et⟩
  · have r0 : Holds r (p.key.run v) := ev
    have r1 : Holds (complementRow r) (p.key.run u) := eu
    obtain ⟨s,es,_⟩ := intersect_model_exact hp (singleton_bounded bl) lv mv (singleton_model r0)
    obtain ⟨t,et,_⟩ := intersect_model_exact hp (complement_bounded bl) lu mu (singleton_model r1)
    exact ⟨r,s,t,split,bl,es,et⟩
  · exact False.elim (dm (eu.trans ev.symm))

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

def zeroWord (p : Space) : Bits := p.key.run (List.replicate p.key.free false)

theorem zero_word_model {n : Nat} {p : Space} (hp : p.Valid n) :
    (zeroWord p).length=n ∧ systemTest p.basis (zeroWord p)=true := by
  have h := key_run_model hp (List.replicate p.key.free false) (by simp)
  exact ⟨h.1,(system_test_exact _ _).mpr h.2⟩

theorem empty_if_mass_zero {es : Events} (h : mass es=0) : es=[] := by
  cases es with
  | nil => rfl
  | cons s es =>
    change 2^s.key.free+mass es=0 at h
    have pos : 0<(2:Nat)^s.key.free := Nat.pow_pos (by decide)
    omega

theorem zero_dim_allowed {n : Nat} {p : Problem}
    (hp : p.Valid n) (dim : p.1.key.free=0) (positive : early p=true) :
    allowed p (zeroWord p.1)=true := by
  have h : mass p.2<2^p.1.key.free := by simpa [early] using positive
  rw [dim] at h
  have e := empty_if_mass_zero (by omega : mass p.2=0)
  simp [allowed,e,hit,(zero_word_model hp.1).2]

def halves (n : Nat) (p : Problem) : Option (Problem × Problem) := do
  let r ← splitRow p.1
  let s ← intersect n p.1 [r]
  let t ← intersect n p.1 [complementRow r]
  return ((s,cutEvents n r p.2),(t,cutEvents n (complementRow r) p.2))

theorem half_inherit {n : Nat} {p : Problem} {r : Row} {s : Space} {a : Bits}
    (hp : p.Valid n) (hr : r.1.length≤n) (e : intersect n p.1 [r]=some s)
    (len : a.length=n) (yes : allowed (s,cutEvents n r p.2) a=true) :
    allowed p a=true := by
  have ex := intersect_exact hp.1 (singleton_bounded hr) len
  rw [e,singleton_system_test] at ex
  change systemTest s.basis a=(systemTest p.1.basis a && rowTest r a) at ex
  unfold allowed at yes ⊢
  simp only [cut_hit hr hp.2 len,ex] at yes
  cases a1 : systemTest p.1.basis a <;> cases a2 : rowTest r a <;> cases a3 : hit p.2 a <;>
    simp [a1,a2,a3] at yes ⊢

theorem halves_info {n : Nat} {p : Problem} (hp : p.Valid n) (pos : 0<p.1.key.free) :
    ∃ l r,halves n p=some (l,r) ∧ l.Valid n ∧ r.Valid n ∧
      p.1.key.free=l.1.key.free+1 ∧ l.1.key.free=r.1.key.free ∧
      (2:Nat)^p.1.key.free=2^l.1.key.free+2^r.1.key.free ∧
      mass p.2=mass l.2+mass r.2 ∧ l.2.length≤p.2.length ∧ r.2.length≤p.2.length ∧
      (∀ a : Bits,a.length=n → allowed l a=true → allowed p a=true) ∧
      (∀ a : Bits,a.length=n → allowed r a=true → allowed p a=true) := by
  obtain ⟨row,s,t,er,hr,es,et⟩ := split_row_exists hp.1 pos
  let l : Problem := (s,cutEvents n row p.2)
  let r : Problem := (t,cutEvents n (complementRow row) p.2)
  have hrc : (complementRow row).1.length≤n := hr
  have dim := cut_dimensions hp.1 hr es et
  exact ⟨l,r,by simp [halves,er,es,et,l,r],
    ⟨intersect_valid hp.1 (singleton_bounded hr) es,cut_events_valid hr hp.2⟩,
    ⟨intersect_valid hp.1 (complement_bounded hr) et,cut_events_valid hrc hp.2⟩,
    dim.1,dim.2,cut_cardinality hp.1 hr es et,split_mass hr hp.2,
    cut_events_length n row p.2,cut_events_length n (complementRow row) p.2,
    fun _ len yes => half_inherit hp hr es len yes,
    fun _ len yes => half_inherit hp hrc et len yes⟩

theorem halves_positive {n : Nat} {p l r : Problem} (hp : p.Valid n)
    (pos : 0<p.1.key.free) (e : halves n p=some (l,r)) (h : early p=true) :
    early l=true ∨ early r=true := by
  obtain ⟨a,b,ep,_,_,_,_,card,masses,_,_,_,_⟩ := halves_info hp pos
  rw [e,Option.some.injEq,Prod.mk.injEq] at ep
  obtain ⟨rfl,rfl⟩ := ep
  have lt : mass p.2<2^p.1.key.free := by simpa [early] using h
  by_cases el : mass l.2<2^l.1.key.free
  · exact Or.inl (decide_eq_true el)
  · exact Or.inr (decide_eq_true (by omega))

def nextHalf (n : Nat) (p : Problem) : Option Problem :=
  match halves n p with
  | none => none
  | some (l,r) => if early l then some l else if early r then some r else none

theorem next_half_info {n : Nat} {p : Problem} (hp : p.Valid n)
    (pos : 0<p.1.key.free) (positive : early p=true) :
    ∃ q,nextHalf n p=some q ∧ q.Valid n ∧ early q=true ∧
      q.1.key.free+1=p.1.key.free ∧ q.2.length≤p.2.length ∧
      ∀ a : Bits,a.length=n → allowed q a=true → allowed p a=true := by
  obtain ⟨l,r,e,hl,hr,dim,same,_,_,ll,rl,li,ri⟩ := halves_info hp pos
  have dis := halves_positive hp pos e positive
  unfold nextHalf
  rw [e]
  by_cases yes : early l=true
  · exact ⟨l,by simp [yes],hl,yes,dim.symm,ll,li⟩
  · have right := dis.resolve_left yes
    exact ⟨r,by simp [yes,right],hr,right,by omega,rl,ri⟩

/-- Try the all-zero free seed first, otherwise follow one of the
two positive-margin halves. The guard makes the partial routine
return none outside its certified domain. -/
def densityWitness (n : Nat) : Nat → Problem → Option Bits
  | 0,p => if allowed p (zeroWord p.1) then some (zeroWord p.1) else none
  | fuel+1,p =>
    if allowed p (zeroWord p.1) then some (zeroWord p.1)
    else if p.1.key.free>0 && early p then
      match nextHalf n p with
      | none => none
      | some q => densityWitness n fuel q
    else none

theorem density_witness_sound {n fuel : Nat} {p : Problem} {a : Bits}
    (hp : p.Valid n) (e : densityWitness n fuel p=some a) :
    a.length=n ∧ allowed p a=true := by
  induction fuel generalizing p with
  | zero =>
    rw [densityWitness] at e
    split at e
    next yes =>
      cases e
      exact ⟨(zero_word_model hp.1).1,yes⟩
    next => contradiction
  | succ fuel ih =>
    rw [densityWitness] at e
    split at e
    next yes =>
      cases e
      exact ⟨(zero_word_model hp.1).1,yes⟩
    next _ =>
      split at e
      next yes =>
        obtain ⟨pos,positive⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨q,eq,hq,_,_,_,inherit⟩ := next_half_info hp (of_decide_eq_true pos) positive
        rw [eq] at e
        obtain ⟨len,ok⟩ := ih hq e
        exact ⟨len,inherit a len ok⟩
      next => contradiction

theorem density_witness_complete {n fuel : Nat} {p : Problem}
    (hp : p.Valid n) (positive : early p=true) (budget : p.1.key.free≤fuel) :
    ∃ a,densityWitness n fuel p=some a := by
  induction fuel generalizing p with
  | zero =>
    have dim : p.1.key.free=0 := by omega
    exact ⟨zeroWord p.1,by simp only [densityWitness,zero_dim_allowed hp dim positive,ite_true]⟩
  | succ fuel ih =>
    rw [densityWitness]
    split
    · exact ⟨zeroWord p.1,rfl⟩
    next no =>
      have pos : 0<p.1.key.free := by
        apply Nat.pos_of_ne_zero
        intro dim
        exact no (zero_dim_allowed hp dim positive)
      obtain ⟨q,e,hq,hpos,dim,_,_⟩ := next_half_info hp pos positive
      have yes : (Decidable.decide (p.1.key.free>0) && early p)=true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true pos,positive⟩
      simp only [yes,ite_true,e]
      exact ih hq hpos (by omega)

def certifiedWitness (n : Nat) (rs : System) (f : FormCNF) : Option Bits := do
  let p ← prepare n rs f
  densityWitness n p.1.key.free p

theorem certified_witness_sound {n : Nat} {rs : System} {f : FormCNF} {a : Bits}
    (hr : Bounded n rs) (hf : FormBounded n f)
    (e : certifiedWitness n rs f=some a) :
    a.length=n ∧ systemTest rs a=true ∧ testForms f a=true := by
  unfold certifiedWitness at e
  cases ep : prepare n rs f with
  | none => simp [ep] at e
  | some p =>
    have h := prepare_info hr hf
    have hp := h.1 p ep
    rw [ep] at e
    obtain ⟨len,ok⟩ := density_witness_sound hp e
    have ex := h.2.2 a len
    rw [ep] at ex
    change allowed p a=(systemTest rs a && testForms f a) at ex
    rw [ok] at ex
    exact ⟨len,Bool.and_eq_true_iff.mp ex.symm⟩

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

/-- Charge one call for each base or event intersection attempted in
a split. The charge is an upper bound also on malformed input, since
the option computation can stop before both halves are constructed. -/
def densityCost (n : Nat) : Nat → Problem → Nat
  | 0,_ => 0
  | fuel+1,p =>
    if allowed p (zeroWord p.1) then 0
    else if p.1.key.free>0 && early p then
      2+2*p.2.length+(match nextHalf n p with
      | none => 0
      | some q => densityCost n fuel q)
    else 0

theorem density_cost_bound {n fuel : Nat} {p : Problem} (hp : p.Valid n) :
    densityCost n fuel p≤2*fuel*(p.2.length+1) := by
  induction fuel generalizing p with
  | zero => simp [densityCost]
  | succ fuel ih =>
    rw [densityCost]
    split
    · exact Nat.zero_le _
    · split
      next yes =>
        obtain ⟨pos,positive⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨q,e,hq,_,_,le,_⟩ := next_half_info hp (of_decide_eq_true pos) positive
        rw [e]
        have bound := ih hq
        have le' := Nat.mul_le_mul_left (2*fuel) (Nat.add_le_add_right le 1)
        have eq : 2*(fuel+1)*(p.2.length+1)=2*fuel*(p.2.length+1)+2*(p.2.length+1) := by
          rw [Nat.mul_add 2 fuel 1,Nat.mul_one,Nat.add_mul]
        change 2+2*p.2.length+densityCost n fuel q≤2*(fuel+1)*(p.2.length+1)
        rw [eq]
        omega
      next => exact Nat.zero_le _

theorem certified_witness_complete {n : Nat} {rs : System} {f : FormCNF} {p : Problem}
    (hr : Bounded n rs) (hf : FormBounded n f)
    (ep : prepare n rs f=some p) (positive : early p=true) :
    ∃ a,certifiedWitness n rs f=some a := by
  obtain ⟨a,e⟩ := density_witness_complete ((prepare_info hr hf).1 p ep) positive (Nat.le_refl _)
  exact ⟨a,by simp [certifiedWitness,ep,e]⟩

theorem prepared_witness_cost {n : Nat} {rs : System} {f : FormCNF} {p : Problem}
    (hr : Bounded n rs) (hf : FormBounded n f) (ep : prepare n rs f=some p) :
    densityCost n p.1.key.free p≤2*n*(f.length+1) := by
  have h := density_cost_bound (fuel:=p.1.key.free) ((prepare_info hr hf).1 p ep)
  obtain ⟨le,dim⟩ := prepare_length hr hf ep
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left 2 dim) (Nat.add_le_add_right le 1))

end PvsNP.CNF.Affine.Union
