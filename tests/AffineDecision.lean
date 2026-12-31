import PvsNP.AffineCount

open PvsNP PvsNP.CNF
open Affine
open BooleanPolynomial (cubeCount)
open ParityProjection (words value)
open DecisionSimplify (preprocess restore)

def localEquationTest (r : Row) (w : Bits) : Bool := dot r.1 w==r.2

def localSystemTest (rs : System) (w : Bits) : Bool := rs.all fun r => localEquationTest r w

def randomSystem (seed n m : Nat) : System := Id.run do
  let mut state := seed
  let mut rs := []
  for _ in List.range m do
    let mut cs := []
    for _ in List.range n do
      state := (1664525*state+1013904223)%4294967296
      cs := ((state/65536)%2==1)::cs
    state := (1664525*state+1013904223)%4294967296
    rs := (cs,(state/65536)%2==1)::rs
  return rs

def randomCNF (seed n m : Nat) : Formula := Id.run do
  let mut state := seed
  let mut f := []
  for _ in List.range m do
    let mut c := []
    for _ in List.range 3 do
      state := (1664525*state+1013904223)%4294967296
      c := ⟨(state/65536)%n,(state/256)%2==1⟩::c
    f := c::f
  return f

def equalityPath (n : Nat) : Formula :=
  (List.range (n-1)).flatMap fun i => parityCNF [i,i+1] false

def equalityCycle (n : Nat) (odd : Bool) : Formula :=
  equalityPath n++parityCNF [n-1,0] odd

def gridEdges (side : Nat) : List (Nat × Nat) :=
  (List.range (side*side)).flatMap fun i =>
    (if i%side+1<side then [(i,i+1)] else [])++
    (if i/side+1<side then [(i,i+side)] else [])

def tseitin (side : Nat) (odd : Bool) : Formula × Nat :=
  let es := gridEdges side
  let f := (List.range (side*side)).flatMap fun v =>
    let incident := (List.range es.length).filter fun i =>
      let e := es[i]!
      e.1==v || e.2==v
    parityCNF incident (odd && v==0)
  (f,es.length)

def mixedBase (n : Nat) : Formula :=
  (List.range (n-3)).flatMap fun i => parityCNF [i,i+3] false

def mixedSat (n : Nat) : Formula :=
  mixedBase n++[[⟨0,true⟩,⟨1,true⟩,⟨2,true⟩],[⟨0,false⟩,⟨1,false⟩,⟨2,false⟩]]

/-- Each clause blocks one assignment to three linked classes. The eight
clauses use different scopes, so no individual scope implies parity. -/
def mixedUnsat (n : Nat) : Formula :=
  mixedBase n++((words 3).zipIdx.map fun (w,j) => forbid [3*j,3*j+1,3*j+2] w)

def showPlan (cap n : Nat) (f : Formula) : String :=
  let rs := extract cap n f
  match buildPlan n rs with
  | none => s!"rows={rs.length}, inconsistent, certificate={contradiction rs}"
  | some p => s!"rows={rs.length}, free={p.freeCount}, affine={fullyAffine cap n f}"

def main : IO Unit := do
  for seed in List.range 100 do
    let n := seed%9
    let rs := randomSystem seed n (seed%12)
    let brute := (words n).filter (localSystemTest rs)
    match buildPlan n rs with
    | none => unless brute.isEmpty do throw (IO.userError "false affine rejection")
    | some p =>
      let ws := solutionWords p
      unless ws.length==brute.length && ws.eraseDups.length==ws.length &&
        ws.all (fun w => brute.contains w) && p.width==n do
        throw (IO.userError "affine parametrization mismatch")
    unless (solve n rs).isSome==(!brute.isEmpty) do throw (IO.userError "Gaussian mismatch")
  IO.println "100 affine systems: complete exact parameterizations agree with enumeration"
  let mut satCases := 0
  let mut unsatCases := 0
  for seed in List.range 100 do
    let n := 7
    let f := randomCNF seed n (15+seed%36)
    let brute := cubeCount n f>0
    if brute then satCases := satCases+1 else unsatCases := unsatCases+1
    for budget in [0,3,7] do
      unless Affine.decide 4 budget f==brute && Affine.decideResidual 4 budget f==brute && Affine.decideForms 4 budget f==brute && Affine.decideHybrid 4 budget f==brute do throw (IO.userError "hybrid decision mismatch")
    let (g,trail) := preprocess f
    for w in words n do
      unless test g (value w)==test f (restore trail (value w)) do
        throw (IO.userError "simplifier witness mismatch")
  unless satCases>0 && unsatCases>0 do throw (IO.userError "random suite lacks both outcomes")
  IO.println s!"Random CNFs: SAT={satCases}, UNSAT={unsatCases}, all three budget paths and restored models agree"
  for n in [3,32,128,256] do
    for odd in [false,true] do
      let f := equalityCycle n odd
      unless fullyAffine 2 n f && (planSAT 2 0 n f)==(!odd) do
        throw (IO.userError "cycle result mismatch")
      IO.println s!"cycle n={n}, odd={odd}: {showPlan 2 n f}"
  for side in [2,4,8,12] do
    for odd in [false,true] do
      let (f,n) := tseitin side odd
      unless fullyAffine 4 n f && (nonlinear 4 n f).isEmpty && (planSAT 4 0 n f)==(!odd) && residualSAT 4 0 n f==(!odd) do
        throw (IO.userError "Tseitin result mismatch")
      if odd then
        unless contradiction (extract 4 n f) do throw (IO.userError "missing algebraic contradiction")
      IO.println s!"Tseitin {side}x{side}, vars={n}, clauses={f.length}, odd={odd}: {showPlan 4 n f}"
  for n in [24,96,300] do
    for (f,expected) in [(mixedSat n,true),(mixedUnsat n,false)] do
      let rs := extract 3 n f
      match buildPlan n rs with
      | none => throw (IO.userError "unexpected mixed affine inconsistency")
      | some p =>
        unless p.freeCount==3 && !fullyAffine 3 n f &&
          !test f (value (p.run [])) && searchPlan p f==expected &&
          Affine.decide 3 3 f==expected && Affine.decideResidual 3 3 f==expected && searchResidual 3 n p f==expected && searchForms 3 n p f==expected && (countResidual 3 n p f>0)==expected && Affine.decideHybrid 3 3 f==expected do throw (IO.userError "mixed search mismatch")
        let residual := nonlinear 3 n f
        unless residual.length==(if expected then 2 else 8) do throw (IO.userError "nonlinear residual mismatch")
        IO.println s!"mixed vars={n}, clauses={f.length}, nonlinear={residual.length}, independent bits={p.freeCount}, candidates={2^p.freeCount}, SAT={expected}"
  for k in [10,100,300] do
    let n := 2*k
    let pairs := (List.range k).flatMap fun i => parityCNF [2*i,2*i+1] false
    let pos := (List.range k).map fun i => (⟨2*i,true⟩ : Literal)
    let neg := (List.range k).map fun i => (⟨2*i,false⟩ : Literal)
    let f := pairs++[pos,neg]
    match buildPlan n (extract 3 n f) with
    | none => throw (IO.userError "wide residual false inconsistency")
    | some p =>
      let g := nonlinear 3 n f
      let c := countResidual 3 n p f
      unless p.freeCount==k && g.length==2 && c==2^k-2 &&
        !test f (value (p.run [])) && hybridSAT 3 2 n f do
        throw (IO.userError "clause-event count mismatch")
      IO.println s!"wide residual: vars={n}, free={k}, nonlinear={g.length}, Gaussian calls={2^g.length}, exact count=2^{k}-2"
  let f := DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges 16)
  let (g,trail) := preprocess f
  unless g.isEmpty && test f (restore trail (fun _ => false)) && Affine.decide 4 0 f do
    throw (IO.userError "positive grid preprocessing mismatch")
  IO.println s!"positive grid16: {f.length} clauses -> {g.length}, trail={trail.length}, no counting"
  let largeNames : Formula := [[⟨1000000,true⟩,⟨9000000,false⟩],[⟨1000000,false⟩,⟨9000000,true⟩]]
  unless (compactNames largeNames).length==2 && Affine.decide 2 0 largeNames do
    throw (IO.userError "distinct renumbering mismatch")
  IO.println "Sparse input names compacted to two variables"
