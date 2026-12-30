import PvsNP.CNFBound.Growth
import PvsNP.CNFTrial

/-!
A direct time lower bound for the concrete NP-complete language. For every
fixed machine, every sufficiently large length has a *canonical* input on
which the machine is wrong or exceeds n + floor(n / (256 floor(log₂ n))).
The bound is below general polynomial time.
-/
set_option autoImplicit false
namespace PvsNP.CNFBound
open CNF Locality

def Answers (m : Machine) (x : Bits) (fuel : Nat) : Prop :=
  ∃ b, m.eval x [] fuel = some b ∧ (LanguageOfCNF x ↔ b=true)

theorem Answers.mono {m : Machine} {x : Bits} {s t : Nat} (h : Answers m x s) (le : s ≤ t) :
    Answers m x t := by
  obtain ⟨b,r,e⟩ := h
  exact ⟨b,m.run_mono _ _ le _ _ r,e⟩

def Covers (m : Machine) (d : Formula) (k r : Nat) : Prop :=
  ∀ xs ∈ tables k (2^k), ∀ p : Bits, p.length=2*k →
    Answers m (padded d k xs ++ ask p) ((formulaCode d).length+startSize k+r)

theorem Covers.injective {m : Machine} {d : Formula} {k r : Nat}
    (h : Covers m d k r) (hd : Harmless d) {xs ys : List Bits}
    (hx : xs ∈ tables k (2^k)) (hy : ys ∈ tables k (2^k))
    (e : observe m r (padded d k xs) = observe m r (padded d k ys)) : xs=ys := by
  apply distinguish hx hy
  intro p hp
  have lx := padded_length d hx
  have ly := padded_length d hy
  have same := same_answer m (lx.trans ly.symm) e (ask p)
  rw [lx,ly] at same
  obtain ⟨b,hb,eb⟩ := h xs hx p hp
  obtain ⟨c,hc,ec⟩ := h ys hy p hp
  have eq := Option.some.inj (hb.symm.trans (same.trans hc))
  rw [← remove_padding hd,← remove_padding hd k ys,eb,ec,eq]

theorem Covers.capacity_required {m : Machine} {d : Formula} {k r : Nat}
    (h : Covers m d k r) (hd : Harmless d) :
    2^(k*2^k) ≤ capacity m.q ((formulaCode d).length + startSize k) r := by
  let v := fun xs => observe m r (padded d k xs)
  have uniq : ((tables k (2^k)).map v).Nodup := Lookup.map_unique (table_unique _ _)
    (fun _ hx _ hy => h.injective hd hx hy)
  have sub : (tables k (2^k)).map v ⊆ views m.q ((formulaCode d).length+startSize k) r := by
    intro y hy
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hy
    rw [← padded_length d hx]
    exact mem_views _ _ _
  simpa only [List.length_map,table_count,views_length] using uniq.length_le_of_subset sub

theorem capacity_estimate {q k n : Nat} (hq : q ≤ 2^k) (hn : n ≤ (k*2^k)*(16*k))
    (r : Nat) : capacity q n r ≤ 2^(4*k+8*r+11) := by
  have cells : 3^(4*r+2) ≤ 2^(8*r+4) := by
    rw [show 8*r+4 = 2*(4*r+2) by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have main : q * ((2*n+1)*3^(4*r+2)) ≤ 2^(4*k+8*r+10) := by
    rw [show 4*k+8*r+10 = k+((3*k+6)+(8*r+4)) by omega,
      Nat.pow_add 2 k,Nat.pow_add 2 (3*k+6)]
    exact Nat.mul_le_mul hq (Nat.mul_le_mul (position_estimate hn) cells)
  have pos := Nat.lt_two_pow_self (n:=4*k+8*r+10)
  unfold capacity
  rw [Nat.pow_succ 2 (4*k+8*r+10)]
  omega

theorem not_covers (m : Machine) {k : Nat} (hk : 10 ≤ k) (hq : m.q ≤ 2^k)
    {d : Formula} (hd : Harmless d) (hn : (formulaCode d).length + startSize k ≤ (k*2^k)*(16*k)) :
    ¬ Covers m d k (querySize (2*k)+extra k) := by
  intro h
  have le := Nat.le_trans (h.capacity_required hd) (capacity_estimate hq hn _)
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (gap k hk)) le

/-- An explicit finite family of valid formulas at the chosen length.
    Both the padding and the state bound are uniform over all candidates. -/
theorem obstruction (m : Machine) {k n : Nat} (hk : 10 ≤ k) (hq : m.q ≤ 2^k)
    {d : Formula} (hd : Harmless d) (len : (formulaCode d).length + size k = n)
    (upper : n ≤ (k*2^k)*(16*k)) :
    ∃ F : Formula, (formulaCode F).length=n ∧ ¬ Answers m (formulaCode F) (n+extra k) := by
  apply Classical.byContradiction
  intro no
  unfold size at len
  apply not_covers m hk hq hd (by omega)
  intro xs hx p hp
  have e := padded_code d k xs p
  have l : (padded d k xs ++ ask p).length = n := by
    rw [List.length_append,padded_length d hx,ask,query_size,hp]
    omega
  rw [show (formulaCode d).length+startSize k+(querySize (2*k)+extra k) = n+extra k by omega]
  exact Classical.byContradiction fun bad => no ⟨_,e ▸ l,e ▸ bad⟩

theorem uniform_length {k₀ n : Nat} (hk : 10 ≤ k₀) (large : size k₀ + 104 ≤ n)
    (m : Machine) (hq : m.q ≤ 2^k₀) :
    ∃ F : Formula, (formulaCode F).length=n ∧ ¬ Answers m (formulaCode F) (n+overhead n) := by
  obtain ⟨k,low,high,top⟩ := cutoff k₀ n large
  have ten := Nat.le_trans hk low
  have num := Nat.le_trans hq (Nat.pow_le_pow_right (by decide) low)
  have bound := Nat.le_trans (Nat.le_of_lt top) (size_upper k ten)
  obtain ⟨d,hd,pad⟩ := exact_padding (n-size k) (by omega)
  obtain ⟨F,len,bad⟩ := obstruction m ten num hd (by omega : (formulaCode d).length+size k=n) bound
  exact ⟨F,len,fun h => bad (h.mono (Nat.add_le_add_left (overhead_le ten (by omega) bound) n))⟩

theorem every_large_length (m : Machine) :
    ∃ N, ∀ n, N ≤ n → ∃ F : Formula, (formulaCode F).length=n ∧
      ¬ Answers m (formulaCode F) (n + n/(256*n.log2)) := by
  let k := 10+m.q
  have many := Nat.lt_two_pow_self (n:=k)
  exact ⟨size k + 104,fun n h => uniform_length (k₀:=k) (by unfold k; omega) h m
    (by unfold k at *; omega)⟩

/-- Level one already fails at this finite horizon. No enumeration of the
    enormous universal candidate list is needed to prove the trial. -/
theorem level_one : CNFTrial 1 472544 := by
  intro m hm
  have small := (Control.mem_pool _ _).mp hm
  have len : (formulaCode []).length + size 10 = 472544 := by decide
  obtain ⟨F,l,bad⟩ := obstruction m (k:=10) (Nat.le_refl _) (by omega)
    no_padding len (by decide)
  refine ⟨formulaCode F,(Prefix.mem_words _ _).mpr (by omega),by omega,?_⟩
  rw [project_cnf]
  intro h
  apply bad
  apply Answers.mono (s:=(budget 1).atSize (formulaCode F).length) h
  rw [l]
  decide

end PvsNP.CNFBound
