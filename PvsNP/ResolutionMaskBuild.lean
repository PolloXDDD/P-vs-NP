import PvsNP.ResolutionMaskWord

/-! Fixed finite-register implementation of a masked resolution
step. The implementation is constructed from actual indexed bit
reads, unary arithmetic, tests, independent range printing and
word concatenation in the verified Printer language. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Mask
open Printer
variable {X : Type} {Γ : Context X}

theorem bit_builder {width j i : X → Nat} {db : X → Bits}
    (hw : Number Γ width) (hj : Number Γ j) (hi : Number Γ i) (hd : Build Γ db) (b : Bool) :
    Flag Γ (fun x => bit (width x) (db x) (j x) (i x) b) :=
  hd.bitAt (((Number.const 2).mul ((hw.mul hj).add hi)).add (Number.const (signOffset b)))

theorem valid_builder {width rows : X → Nat} {db : X → Bits} {s : X → Step}
    (hw : Number Γ width) (hr : Number Γ rows) (hd : Build Γ db)
    (hx : Number Γ (fun x => (s x).pivot))
    (hp : Number Γ (fun x => (s x).pos))
    (hn : Number Γ (fun x => (s x).neg)) :
    Flag Γ (fun x => flatValid (width x) (rows x) (db x) (s x)) := by
  exact ((((((hp.lt hr).and (hn.lt hr)).and (hx.lt hw)).and
    (bit_builder hw hp hx hd true)).and (bit_builder hw hp hx hd false).not).and
    (bit_builder hw hn hx hd false)).and (bit_builder hw hn hx hd true).not

theorem resolved_builder {width : X → Nat} {db : X → Bits} {s : X → Step}
    (hw : Number Γ width) (hd : Build Γ db)
    (hx : Number Γ (fun x => (s x).pivot))
    (hp : Number Γ (fun x => (s x).pos))
    (hn : Number Γ (fun x => (s x).neg)) :
    Build Γ (fun x => flatResolved (width x) (db x) (s x)) := by
  have idx := Number.index hw
  have ep := hx.up width
  have eq := idx.eq ep
  have bitOf (b : Bool) : Build (Γ.extend width) (fun z =>
      [if z.2.val=(s z.1).pivot then false else
        bit (width z.1) (db z.1) (s z.1).pos z.2.val b ||
        bit (width z.1) (db z.1) (s z.1).neg z.2.val b]) := by
    have p := bit_builder (hw.up width) (hp.up width) idx (hd.up width) b
    have n := bit_builder (hw.up width) (hn.up width) idx (hd.up width) b
    apply (eq.select (Build.const [false]) (p.or n).bit).congr
    intro z
    by_cases h : z.2.val=(s z.1).pivot <;> simp [h]
  exact Build.range hw _ ((bitOf true).append (bitOf false))

theorem flat_step_builder {width rows : X → Nat} {db : X → Bits} {s : X → Step}
    (hw : Number Γ width) (hr : Number Γ rows) (hd : Build Γ db)
    (hx : Number Γ (fun x => (s x).pivot))
    (hp : Number Γ (fun x => (s x).pos))
    (hn : Number Γ (fun x => (s x).neg)) :
    Build Γ (fun x => flatStep (width x) (rows x) (db x) (s x)) := by
  exact (valid_builder hw hr hd hx hp hn).select
    ((Build.const [true]).append (hd.append (resolved_builder hw hd hx hp hn))) (Build.const [false])

/-- In any context supplying a rectangular database and the three
unary fields, the word program returns exactly the checked result,
including rejection. The Build theorem provides an actual fixed
program and a polynomial source-step bound. -/
theorem checked_step_builder {width : X → Nat} {db : X → DB} {s : X → Step}
    (fit : ∀ x,Rect (width x) (db x))
    (hw : Number Γ width) (hr : Number Γ (fun x => (db x).length))
    (hd : Build Γ (fun x => dbBits (db x)))
    (hx : Number Γ (fun x => (s x).pivot))
    (hp : Number Γ (fun x => (s x).pos))
    (hn : Number Γ (fun x => (s x).neg)) :
    Build Γ (fun x => encodeResult (step (width x) (db x) (s x))) :=
  (flat_step_builder hw hr hd hx hp hn).congr fun x => flat_step_exact (fit x) (s x)

end PvsNP.CNF.ResolutionProof.Mask
