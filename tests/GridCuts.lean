import PvsNP.GridGrowth

open PvsNP.CNF
open DecisionDiagram
open DecisionDiagram.Grid

def best (n : Nat) (a : Nat → Bool) : Nat :=
  ([false,true].flatMap fun v => [false,true].map fun p =>
    (selected n a v p).length).foldl max 0

def balancedB (n : Nat) (a : Nat → Bool) : Bool :=
  decide (n*n≤4*coloredCount n (colorAt n a false) ∧
    n*n≤4*coloredCount n (fun r c => !(colorAt n a false r c)))

def main : IO Unit := do
  for n in [2,3] do
    let ws := (ParityProjection.words (n*n)).filter fun w =>
      balancedB n (ParityProjection.value w)
    let ok := ws.all fun w => n≤8*best n (ParityProjection.value w)
    unless ok do throw (IO.userError "balanced cut bound mismatch")
    IO.println s!"grid-{n}: checked all {ws.length} balanced colorings"
  for n in [8,16,32,64,128] do
    let half := fun i => decide (i<n*n/2)
    let check := fun i => (i/n+i%n)%2==0
    IO.println s!"grid-{n}: row-half selected={best n half}, checkerboard selected={best n check}, proved exponent≥{(n+7)/8}"
