import PvsNP.Dominance

/-! The dual signed transform of coverage: exact model counting using
uncovered-clause events, without enumerating assignment masks. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def indicator (b : Bool) : Int := if b then 1 else 0

theorem indicator_and (a b : Bool) :
    indicator (a && b)=indicator a*indicator b := by
  cases a <;> cases b <;> rfl

def total : Nat → (Bits → Int) → Int
  | 0,f => f []
  | n+1,f => total n (fun w => f (false::w))+total n (fun w => f (true::w))

/-- Inclusion-exclusion, recursively assigning positive weight to an
unselected clause and negative weight to a selected clause. -/
def signed : Nat → (Bits → Int) → Int
  | 0,f => f []
  | n+1,f => signed n (fun w => f (false::w))-signed n (fun w => f (true::w))

theorem total_add (n : Nat) (f g : Bits → Int) :
    total n (fun w => f w+g w)=total n f+total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem total_mul (n : Nat) (k : Int) (f : Bits → Int) :
    total n (fun w => k*f w)=k*total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [total,ih,Int.mul_add]

theorem signed_add (n : Nat) (f g : Bits → Int) :
    signed n (fun w => f w+g w)=signed n f+signed n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [signed,ih]; omega

theorem signed_mul (n : Nat) (k : Int) (f : Bits → Int) :
    signed n (fun w => k*f w)=k*signed n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [signed,ih,Int.mul_sub]

theorem total_congr (n : Nat) {f g : Bits → Int}
    (h : ∀ w, w.length=n → f w=g w) : total n f=total n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun w len => h (false::w) (by simp [len])),
      ih (fun w len => h (true::w) (by simp [len]))]

theorem signed_congr (n : Nat) {f g : Bits → Int}
    (h : ∀ w, w.length=n → f w=g w) : signed n f=signed n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [signed]
    rw [ih (fun w len => h (false::w) (by simp [len])),
      ih (fun w len => h (true::w) (by simp [len]))]

theorem exchange (m n : Nat) (f : Bits → Bits → Int) :
    signed m (fun s => total n (fun w => f s w))=
      total n (fun w => signed m (fun s => f s w)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [total,signed_add,ih]

/-- True exactly when no selected coordinate is covered. Unequal
lengths are rejected, unlike truncated zip. -/
def disjoint : Bits → Bits → Bool
  | [],[] => true
  | a::as,s::ss => !(a && s) && disjoint as ss
  | _,_ => false

theorem disjoint_zero (s : Bits) : disjoint (List.replicate s.length false) s=true := by
  induction s with
  | nil => rfl
  | cons b bs ih => simp [disjoint,ih,List.replicate_succ]

theorem disjoint_union {a b s : Bits} (la : a.length=s.length) (lb : b.length=s.length) :
    disjoint (union a b) s=(disjoint a s && disjoint b s) := by
  induction s generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [disjoint,union]
  | cons x xs ih =>
    cases a with
    | nil => simp at la
    | cons y ys =>
      cases b with
      | nil => simp at lb
      | cons z zs =>
        have e := ih (a := ys) (b := zs) (by simpa using la) (by simpa using lb)
        change (!((y || z) && x) && disjoint (union ys zs) xs)=
          ((!(y && x) && disjoint ys xs) && (!(z && x) && disjoint zs xs))
        rw [e]
        cases x <;> cases y <;> cases z <;> simp

theorem cancellation (a : Bits) :
    signed a.length (fun s => indicator (disjoint a s))=indicator (a.all id) := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,signed,disjoint]
    change signed bs.length (fun s => indicator (!(b && false) && disjoint bs s))-
      signed bs.length (fun s => indicator (!(b && true) && disjoint bs s))=_
    cases b with
    | false => simp [List.all_cons,indicator]
    | true =>
      simp only [Bool.and_false,Bool.not_false,Bool.true_and,Bool.and_true,
        Bool.not_true,Bool.false_and,List.all_cons,id_eq]
      have z : signed bs.length (fun _ => indicator false)=0 := by
        have h := signed_mul bs.length 0 (fun _ => (1 : Int))
        simpa [indicator] using h
      rw [ih,z,Int.sub_zero]

def available (r : Row) (s : Bits) : Int :=
  indicator (disjoint (choice r false) s)+indicator (disjoint (choice r true) s)

def eventCount (rs : List Row) (s : Bits) : Int :=
  (rs.map fun r => available r s).prod

theorem collect_rect_length {m : Nat} {rs : List Row} (rect : Rectangular m rs)
    (w : Bits) : (collect m rs w).length=m := by
  induction rs generalizing w with
  | nil => cases w <;> simp [collect]
  | cons r rs ih =>
    have rr := rect r (by simp)
    have ht : Rectangular m rs := fun r hr => rect r (by simp [hr])
    cases w with
    | nil => simp [collect]
    | cons b w =>
      have len : (choice r b).length=m := by cases b <;> simp [choice,rr]
      simp [collect,union,len,ih ht w]

theorem event_count {m : Nat} {rs : List Row} (rect : Rectangular m rs)
    {s : Bits} (len : s.length=m) :
    eventCount rs s=total rs.length (fun w => indicator (disjoint (collect m rs w) s)) := by
  induction rs with
  | nil =>
    change 1=indicator (disjoint (List.replicate m false) s)
    rw [←len,disjoint_zero]
    rfl
  | cons r rs ih =>
    have rr := rect r (by simp)
    have ht : Rectangular m rs := fun r hr => rect r (by simp [hr])
    have eq (b : Bool) :
        total rs.length (fun w => indicator (disjoint (collect m (r::rs) (b::w)) s))=
          indicator (disjoint (choice r b) s)*eventCount rs s := by
      rw [ih ht,←total_mul]
      apply total_congr
      intro w _
      have a : (choice r b).length=s.length := by cases b <;> simp [choice,rr,len]
      have c : (collect m rs w).length=s.length := by rw [collect_rect_length ht,len]
      rw [collect,disjoint_union a c,indicator_and]
    simp only [eventCount,List.map_cons,List.prod_cons,List.length_cons,total]
    change available r s*eventCount rs s=_
    rw [eq false,eq true,available,Int.add_mul]

def modelCount (m : Nat) (rs : List Row) : Int :=
  total rs.length (fun w => indicator (accepts m rs w))

def algebraicCount (m : Nat) (rs : List Row) : Int :=
  signed m (eventCount rs)

theorem algebraic_exact {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    algebraicCount m rs=modelCount m rs := by
  unfold algebraicCount modelCount
  rw [signed_congr m (fun _ len => event_count rect len),exchange]
  apply total_congr
  intro w _
  have l := collect_rect_length rect w
  have h := cancellation (collect m rs w)
  rw [l] at h
  exact h

theorem total_nonneg (n : Nat) (f : Bits → Bool) :
    0≤total n (fun w => indicator (f w)) := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [total,indicator,h]
  | succ n ih =>
    exact Int.add_nonneg (ih (fun w => f (false::w))) (ih (fun w => f (true::w)))

theorem total_positive (n : Nat) (f : Bits → Bool) :
    0<total n (fun w => indicator (f w)) ↔ ∃ w : Bits, w.length=n ∧ f w=true := by
  induction n generalizing f with
  | zero =>
    change 0<indicator (f []) ↔ _
    cases h : f [] <;> simp [indicator,h]
  | succ n ih =>
    have lo := total_nonneg n (fun w => f (false::w))
    have hi := total_nonneg n (fun w => f (true::w))
    change 0<total n (fun w => indicator (f (false::w)))+
      total n (fun w => indicator (f (true::w))) ↔ _
    have dis : 0<total n (fun w => indicator (f (false::w)))+
        total n (fun w => indicator (f (true::w))) ↔
        0<total n (fun w => indicator (f (false::w))) ∨
        0<total n (fun w => indicator (f (true::w))) := by omega
    rw [dis,ih,ih]
    constructor
    · rintro (⟨w,len,h⟩ | ⟨w,len,h⟩)
      · exact ⟨false::w,by simp [len],h⟩
      · exact ⟨true::w,by simp [len],h⟩
    · rintro ⟨w,len,h⟩
      cases w with
      | nil => simp at len
      | cons b w =>
        cases b
        · exact Or.inl ⟨w,by simpa using len,h⟩
        · exact Or.inr ⟨w,by simpa using len,h⟩

theorem algebraic_sat {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    0<algebraicCount m rs ↔ Nonempty m rs := by
  rw [algebraic_exact rect,modelCount,total_positive]
  rfl

theorem algebraic_cnf (f : Formula) :
    0<algebraicCount f.length (compile f (canonicalOrder f)) ↔ Satisfiable f :=
  (algebraic_sat (compile_rectangular f (canonicalOrder f))).trans (canonical_nonempty f)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def signWord : Bits → Int
  | [] => 1
  | b::bs => if b then -(signWord bs) else signWord bs

theorem signed_as_total (m : Nat) (f : Bits → Int) :
    signed m f=total m (fun s => signWord s*f s) := by
  induction m generalizing f with
  | zero => simp [signed,total,signWord]
  | succ m ih =>
    simp only [signed,total,signWord,Bool.false_eq_true,ite_false,ite_true,ih]
    have h : total m (fun w => -signWord w*f (true::w))=
        -total m (fun w => signWord w*f (true::w)) := by
      have e := total_mul m (-1) (fun w => signWord w*f (true::w))
      simpa [Int.neg_mul] using e
    rw [h]
    omega

theorem total_list_sum (m : Nat) (f : Bits → Int) :
    total m f=((ParityProjection.words m).map f).sum := by
  induction m generalizing f with
  | zero => simp [total,ParityProjection.words]
  | succ m ih => simp [total,ParityProjection.words,List.map_append,List.map_map,Function.comp_def,ih]

theorem signed_list_sum (m : Nat) (f : Bits → Int) :
    signed m f=((ParityProjection.words m).map (fun s => signWord s*f s)).sum := by
  rw [signed_as_total,total_list_sum]

theorem signWord_power (s : Bits) :
    signWord s=(-1 : Int)^(s.count true) := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [signWord,ih,Int.pow_succ]

theorem explicit_inclusion_exclusion {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    modelCount m rs=((ParityProjection.words m).map
      (fun s => (-1 : Int)^(s.count true)*eventCount rs s)).sum := by
  rw [←algebraic_exact rect,algebraicCount,signed_list_sum]
  simp only [signWord_power]

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
