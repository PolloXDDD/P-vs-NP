import PvsNP.Printer.Control
import PvsNP.Simulation.ReadTwo.Preload
import PvsNP.WritableMachineClasses

/-! Compile a fixed finite register word program to the real
two-read-head model, then to the original binary work-tape machine.
The two initial words are loaded by charged scans and rewinds.
The output's first bit is the halting answer. -/
set_option autoImplicit false
namespace PvsNP.Printer
open Simulation
open Simulation.Stacks (Store Row Plan Op row update zero empty word)
open ReadTwo (InputPos stayInput stay_input)
open ReadTwo.Stacks (Program)
variable {Q : Type} {n : Nat}

def Code.InsideTwo (c : Code) (m : Program Q (Reg n)) (f : c.Label → Q) (exit : Q) : Prop :=
  ∀ q a r, m.table (f q) a r =
    .inr ((c.dispatch f exit q r).1,stayInput,(c.dispatch f exit q r).2)

theorem Runs.compileTwo {c : Code} {s t : Mem} {cost : Nat} (h : Runs c s t cost)
    (bound : c.high≤n) (m : Program Q (Reg n)) (f : c.Label → Q) (exit : Q)
    (impl : c.InsideTwo m f exit) (x w : Bits) (ip : InputPos) (k : Nat) (b : Bool)
    (after : m.run x w k exit ip (encode n t)=some b) :
    m.run x w (cost+k) (f c.entry) ip (encode n s)=some b := by
  induction h generalizing exit k with
  | assign i a s =>
    rw [Nat.one_add,Program.run,impl]
    simp only [Code.dispatch,stay_input,write_correct s i a
      (show a.high≤n from Nat.le_trans (Nat.le_max_right _ _) bound)]
    exact after
  | @seq u v s t r a b _ _ ih₁ ih₂ =>
    rw [Nat.add_assoc]
    have bu : u.high≤n := Nat.le_trans (Nat.le_max_left _ _) bound
    have bv : v.high≤n := Nat.le_trans (Nat.le_max_right _ _) bound
    have right := ih₂ bv (fun q => f (.inr q)) exit
      (fun q a r => impl (.inr q) a r) k after
    exact ih₁ bu (fun q => f (.inl q)) (f (.inr v.entry))
      (fun q a r => impl (.inl q) a r) (b+k) right
  | @yes i z u v s t a eq _ ih =>
    simp only [Code.high,Nat.max_le] at bound
    rw [Nat.succ_add,Program.run,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,eq,ite_true,stay_input,copy_update]
    exact ih bound.2.1 (fun q => f (some (.inl q))) exit
      (fun q a r => impl (some (.inl q)) a r) k after
  | @no i z u v s t a neq _ ih =>
    simp only [Code.high,Nat.max_le] at bound
    rw [Nat.succ_add,Program.run,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,neq,ite_false,stay_input,copy_update]
    exact ih bound.2.2 (fun q => f (some (.inr q))) exit
      (fun q a r => impl (some (.inr q)) a r) k after
  | @done i u s eq =>
    simp only [Code.high,Nat.max_le] at bound
    rw [Nat.one_add,Program.run,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,eq,List.head?_nil,ite_true,stay_input,copy_update]
    exact after
  | @more i u s t r a b neq _ _ ih₁ ih₂ =>
    have tail := ih₂ bound f exit impl k after
    simp only [Code.high,Nat.max_le] at bound
    have ne : (s i).head?≠none := by simpa using neq
    rw [Nat.succ_add,Nat.add_assoc,Program.run,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,ne,ite_false,stay_input,copy_update]
    exact ih₁ bound.2 (fun q => f (some q)) (f none)
      (fun q a r => impl (some q) a r) (b+k) tail
  | weaken _ le ih => exact m.mono x w (Nat.add_le_add_right le k) _ _ _ (ih bound f exit impl k after)

def initialTwo (x w : Bits) : Mem :=
  set (set (fun _ => []) 0 x) 1 w

def coreTwo (c : Code) (n out : Nat) : Program (Option c.Label) (Reg n) where
  start := some c.entry
  table
    | none,_,r => .inl (r (index n out)==some true)
    | some q,_,r =>
      let d := c.dispatch some none q r
      .inr (d.1,stayInput,d.2)

theorem core_inside (c : Code) (n out : Nat) :
    c.InsideTwo (coreTwo c n out) some none := fun _ _ _ => rfl

theorem core_run {c : Code} {n out : Nat} {x w : Bits} {cost : Nat} {t : Mem}
    (h : Runs c (initialTwo x w) t cost) (high : c.high≤n) (ho : out≤n) :
    (coreTwo c n out).run x w (cost+1) (some c.entry) (0,0) (encode n (initialTwo x w))=
      some ((t out).head?==some true) := by
  have after : (coreTwo c n out).run x w 1 none (0,0) (encode n t)=
      some ((t out).head?==some true) := by
    rw [Program.run]
    simp [coreTwo,read t ho]
  exact h.compileTwo high _ some none (core_inside c n out) x w (0,0) 1 _ after

def selectReg (i : Nat) (r : Reg n) : Bool := r.val==i

def encodeBit (_ : Reg n) (b : Bool) : Symbol := some b

def preloadTwo (c : Code) (n out : Nat) : Program (Bool ⊕ Bool ⊕ Option c.Label) (Reg n) :=
  ReadTwo.Preload.prepend
    (ReadTwo.Preload.prepend (coreTwo c n out) true (selectReg 1) encodeBit)
    false (selectReg 0) encodeBit

theorem preload_store (n : Nat) (x w : Bits) :
    ReadTwo.Preload.suffix (selectReg 1) encodeBit w 0
      (ReadTwo.Preload.suffix (selectReg 0) encodeBit x 0 (zero (Reg n)))=
      encode n (initialTwo x w) := by
  funext j k
  unfold ReadTwo.Preload.suffix selectReg encodeBit encode initialTwo set word
  by_cases h1 : j.val=1
  · simp [h1]
  · by_cases h0 : j.val=0
    · simp [h0]
    · simp [h1,h0,zero,empty]

theorem preload_regs_disjoint (n : Nat) (x : Bits) :
    ∀ r : Reg n,selectReg 1 r=true →
      ReadTwo.Preload.suffix (selectReg 0) encodeBit x 0 (zero (Reg n)) r=empty := by
  intro r h
  have hr : r.val=1 := by simpa [selectReg] using h
  funext j
  simp [ReadTwo.Preload.suffix,selectReg,hr,zero]

theorem preload_exec {c : Code} {n out : Nat} {x w : Bits} {cost : Nat} {t : Mem}
    (h : Runs c (initialTwo x w) t cost) (high : c.high≤n) (ho : out≤n) :
    (preloadTwo c n out).eval x w (2*(x.length+w.length)+5+cost)=
      some ((t out).head?==some true) := by
  unfold Program.eval preloadTwo
  rw [show 2*(x.length+w.length)+5+cost=2*x.length+2+(2*w.length+2+(cost+1)) by omega]
  have hx := ReadTwo.Preload.load_run
    (ReadTwo.Preload.prepend (coreTwo c n out) true (selectReg 1) encodeBit)
    false (selectReg 0) encodeBit x w (zero (Reg n)) 0 (2*w.length+2+(cost+1))
    (fun _ _ => rfl)
  simp only [ReadTwo.Preload.active,ReadTwo.Preload.pos,Bool.false_eq_true,ite_false] at hx
  refine hx.trans ?_
  have hw := ReadTwo.Preload.load_run (coreTwo c n out) true (selectReg 1) encodeBit
    x w (ReadTwo.Preload.suffix (selectReg 0) encodeBit x 0 (zero (Reg n))) 0 (cost+1)
    (preload_regs_disjoint n x)
  simp only [ReadTwo.Preload.active,ReadTwo.Preload.pos,ite_true] at hw
  rw [preload_store] at hw
  exact hw.trans (core_run h high ho)

/-- A single machine works for every input pair and every source
execution satisfying the stated source-cost relation. -/
theorem realizeTwo (c : Code) (out : Nat) :
    ∃ (m : Machine) (k : Nat),0<k ∧ ∀ x w cost t,
      Runs c (initialTwo x w) t cost →
      m.eval x w (k*((2*(x.length+w.length)+5+cost)*
        (2*(2*(x.length+w.length)+5+cost)+2)))=some ((t out).head?==some true) := by
  let n := max (max c.high out) 1
  obtain ⟨m,k,hk,e⟩ := (preloadTwo c n out).realize
  refine ⟨m,k,hk,fun x w cost t h => ?_⟩
  exact (e x w _).trans (preload_exec h (by dsimp [n]; omega) (by dsimp [n]; omega))

/-- A polynomial source clock gives an actual polynomial transition
clock, after charging both loaders and the physical stack sweep. -/
theorem polyTwo (c : Code) (out : Nat) (p : Bound) (answer : Bits → Bits → Bool)
    (h : ∀ x w,∃ t,Runs c (initialTwo x w) t (p.atSize (x.length+w.length)) ∧
      ((t out).head?==some true)=answer x w) :
    ∃ (m : Machine) (q : Bound), ∀ x w,
      m.eval x w (q.atSize (x.length+w.length))=some (answer x w) := by
  obtain ⟨m,k,_,e⟩ := realizeTwo c out
  refine ⟨m,simulationBound k (preloadBound p),fun x w => ?_⟩
  obtain ⟨t,rt,ans⟩ := h x w
  have ex := e x w _ t rt
  rw [ans] at ex
  exact m.run_mono x w (loaded_simulation_bound k p x w) _ (answer x w) ex

end PvsNP.Printer
