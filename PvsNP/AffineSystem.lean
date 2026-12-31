import PvsNP.ParityProjection

/-! Exact Gaussian elimination over F₂, with executable back substitution.
The coefficient vectors are finite bit lists, zero-padded on the right. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (parity)

abbrev Row := Bits × Bool
abbrev System := List Row

def dot : Bits → Bits → Bool
  | [],_ => false
  | _,[] => false
  | c::cs,b::bs => Bool.xor (c && b) (dot cs bs)

def addBits : Bits → Bits → Bits
  | [],v => v
  | u,[] => u
  | c::cs,d::ds => Bool.xor c d::addBits cs ds

def addRow (r s : Row) : Row := (addBits r.1 s.1,Bool.xor r.2 s.2)

def Holds (r : Row) (a : Bits) : Prop := dot r.1 a=r.2
def Model (rs : System) (a : Bits) : Prop := ∀ r∈rs,Holds r a

def Bounded (n : Nat) (rs : System) : Prop := ∀ r∈rs,r.1.length≤n

theorem dot_add (u v a : Bits) :
    dot (addBits u v) a=Bool.xor (dot u a) (dot v a) := by
  induction u generalizing v a with
  | nil =>
    cases a <;> simp [addBits,dot]
  | cons c cs ih =>
    cases v with
    | nil => cases a <;> simp [addBits,dot]
    | cons d ds =>
      cases a with
      | nil => rfl
      | cons b bs =>
        simp only [dot,addBits,ih]
        cases c <;> cases d <;> cases b <;> cases dot cs bs <;> cases dot ds bs <;> decide

theorem add_row_holds {r s : Row} {a : Bits} (h : Holds r a) :
    Holds (addRow r s) a ↔ Holds s a := by
  unfold Holds addRow at *
  simp only [dot_add]
  rw [h]
  cases r.2 <;> cases s.2 <;> cases dot s.1 a <;> decide

def head (r : Row) : Bool := r.1.headD false
def tail (r : Row) : Row := (r.1.tail,r.2)

theorem dot_cons (cs : Bits) (b : Bool) (a : Bits) :
    dot cs (b::a)=Bool.xor (cs.headD false && b) (dot cs.tail a) := by
  cases cs <;> simp [dot]

theorem tail_holds {r : Row} (h : head r=false) (b : Bool) (a : Bits) :
    Holds r (b::a) ↔ Holds (tail r) a := by
  unfold Holds tail
  rw [dot_cons]
  simp [head] at h
  simp [h]

theorem pivot_holds {r : Row} (h : head r=true) (a : Bits) :
    Holds r (Bool.xor r.2 (dot r.1.tail a)::a) := by
  unfold Holds
  rw [dot_cons]
  change r.1.headD false=true at h
  rw [h]
  cases r.2 <;> cases dot r.1.tail a <;> decide

theorem head_add (r s : Row) :
    head (addRow r s)=Bool.xor (head r) (head s) := by
  rcases r with ⟨u,b⟩
  rcases s with ⟨v,c⟩
  cases u <;> cases v <;> simp [head,addRow,addBits]

def reduceRow (p r : Row) : Row :=
  if head r then tail (addRow p r) else tail r

def reduce (rs : System) (p : Option Row) : System :=
  match p with
  | none => rs.map tail
  | some r => rs.map (reduceRow r)

theorem reduce_row_exact {p r : Row} {b : Bool} {a : Bits}
    (hp : head p=true) (h : Holds p (b::a)) :
    Holds (reduceRow p r) a ↔ Holds r (b::a) := by
  unfold reduceRow
  split
  next hr =>
    have hz : head (addRow p r)=false := by simp [head_add,hp,hr]
    exact (tail_holds hz b a).symm.trans (add_row_holds h)
  next hr =>
    exact (tail_holds (Bool.eq_false_iff.mpr hr) b a).symm

theorem reduce_some_exact {rs : System} {p : Row} {b : Bool} {a : Bits}
    (hp : head p=true) (h : Holds p (b::a)) :
    Model (reduce rs (some p)) a ↔ Model rs (b::a) := by
  constructor
  · intro m r hr
    exact (reduce_row_exact hp h).mp (m _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · intro m r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (reduce_row_exact hp h).mpr (m s hs)

theorem reduce_none_exact {rs : System} {b : Bool} {a : Bits}
    (h : ∀ r∈rs,head r=false) :
    Model (reduce rs none) a ↔ Model rs (b::a) := by
  constructor
  · intro m r hr
    exact (tail_holds (h r hr) b a).mpr (m _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  · intro m r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (tail_holds (h s hs) b a).mp (m s hs)

theorem add_bits_length (u v : Bits) : (addBits u v).length=max u.length v.length := by
  induction u generalizing v with
  | nil => simp [addBits]
  | cons c cs ih =>
    cases v with
    | nil => simp [addBits]
    | cons d ds => simp [addBits,ih]

theorem reduce_length (rs : System) (p : Option Row) : (reduce rs p).length=rs.length := by
  cases p <;> simp [reduce]

theorem reduce_bounded {n : Nat} {rs : System} {p : Option Row}
    (h : Bounded (n+1) rs) (hp : ∀ r, p=some r → r∈rs) :
    Bounded n (reduce rs p) := by
  cases p with
  | none =>
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have l := h s hs
    simp [tail]
    omega
  | some pivot =>
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have l := h s hs
    have lp := h pivot (hp pivot rfl)
    unfold reduceRow
    split
    · simp [tail,addRow,add_bits_length]
      omega
    · simp [tail]
      omega

def select (rs : System) : Option Row := rs.find? head

theorem selected {rs : System} {p : Row} (h : select rs=some p) :
    p∈rs ∧ head p=true := ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

theorem no_pivot {rs : System} (h : select rs=none) : ∀ r∈rs,head r=false := by
  intro r hr
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h r hr)

/-- The recursive result includes a witness, not just a Boolean flag.
The coefficient width loses one on every call. -/
def solve : Nat → System → Option Bits
  | 0,rs => if rs.all (fun r => !r.2) then some [] else none
  | n+1,rs =>
    let p := select rs
    match solve n (reduce rs p) with
    | none => none
    | some a =>
      match p with
      | none => some (false::a)
      | some r => some (Bool.xor r.2 (dot r.1.tail a)::a)

theorem solve_sound {n : Nat} {rs : System} {a : Bits}
    (h : Bounded n rs) (e : solve n rs=some a) :
    a.length=n ∧ Model rs a := by
  induction n generalizing rs a with
  | zero =>
    unfold solve at e
    split at e
    next yes =>
      have eq := Option.some.inj e
      subst a
      refine ⟨rfl,?_⟩
      intro r hr
      have rhs : r.2=false := by simpa using List.all_eq_true.mp yes r hr
      simp [Holds,rhs]
      have l : r.1=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h r hr))
      simp [l,dot]
    next => contradiction
  | succ n ih =>
    simp only [solve] at e
    cases p : select rs with
    | none =>
      rw [p] at e
      cases t : solve n (reduce rs none) with
      | none => simp [t] at e
      | some w =>
        simp only [t,Option.some.injEq] at e
        subst a
        have q := ih (reduce_bounded h (by simp)) t
        exact ⟨by simp [q.1],(reduce_none_exact (no_pivot p)).mp q.2⟩
    | some r =>
      rw [p] at e
      cases t : solve n (reduce rs (some r)) with
      | none => simp [t] at e
      | some w =>
        simp only [t,Option.some.injEq] at e
        subst a
        have rp := selected p
        have q := ih (reduce_bounded h (by intro z ez; exact Option.some.inj ez ▸ rp.1)) t
        exact ⟨by simp [q.1],(reduce_some_exact rp.2 (pivot_holds rp.2 w)).mp q.2⟩

theorem solve_complete {n : Nat} {rs : System} {a : Bits}
    (h : Bounded n rs) (len : a.length=n) (m : Model rs a) :
    ∃ b,solve n rs=some b := by
  induction n generalizing rs a with
  | zero =>
    have l := List.length_eq_zero_iff.mp len
    subst a
    have all : rs.all (fun r => !r.2)=true := by
      apply List.all_eq_true.mpr
      intro r hr
      have t := m r hr
      have l : r.1=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h r hr))
      simpa [Holds,dot,l] using t.symm
    exact ⟨[],by simp [solve,all]⟩
  | succ n ih =>
    cases a with
    | nil => simp at len
    | cons b a =>
      have al : a.length=n := by simpa using len
      cases p : select rs with
      | none =>
        obtain ⟨w,hw⟩ := ih (reduce_bounded h (by simp)) al ((reduce_none_exact (no_pivot p)).mpr m)
        exact ⟨false::w,by simp [solve,p,hw]⟩
      | some r =>
        have rp := selected p
        obtain ⟨w,hw⟩ := ih (reduce_bounded h (by intro z ez; exact Option.some.inj ez ▸ rp.1)) al
          ((reduce_some_exact rp.2 (m r rp.1)).mpr m)
        exact ⟨Bool.xor r.2 (dot r.1.tail w)::w,by simp [solve,p,hw]⟩

theorem solve_iff {n : Nat} {rs : System} (h : Bounded n rs) :
    (solve n rs).isSome=true ↔ ∃ a : Bits,a.length=n ∧ Model rs a := by
  cases e : solve n rs
  · constructor
    · simp
    · rintro ⟨a,len,m⟩
      obtain ⟨b,hb⟩ := solve_complete h len m
      rw [e] at hb
      contradiction
  · exact ⟨fun _ => ⟨_,solve_sound h e⟩,fun _ => rfl⟩

end PvsNP.CNF.Affine
