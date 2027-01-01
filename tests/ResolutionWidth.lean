import PvsNP.ResolutionParityCertificate
import PvsNP.ResolutionGenerate

open PvsNP PvsNP.CNF
open ResolutionWidth
open BooleanPolynomial (formulaSat)
open ParityProjection (words value parity)

def vertexOK (g : Graph) (v : Nat) (a : Bits) : Bool :=
  parity ((g.incidence v).map (value a))==g.charge v

def selectVertices (w : Bits) : List Nat := (List.range w.length).filter (value w)

def main : IO Unit := do
  for n in [1,2,3] do
    let g := Square.fastGraph n
    let all := words g.edges.length
    let mut ok := 0
    for w in words g.vertices.length do
      let s := selectVertices w
      let sat := all.any fun a => s.all fun v => vertexOK g v a
      unless sat==(s.length<g.vertices.length) do
        throw (IO.userError s!"proper vertex subset: {n}, {s}")
      if sat then ok := ok+1
    unless !all.any (fun a => formulaSat a g.formula) do
      throw (IO.userError "grid is SAT")
    IO.println s!"grid {n}x{n}: all {ok+1} vertex subsets tested; {ok} proper subsets SAT; full UNSAT"
  for n in [1,2] do
    let g := Square.fastGraph n
    let some (ss,t) := ResolutionProof.generate g.formula | throw (IO.userError "generator")
    unless ResolutionProof.verify g.formula ss do throw (IO.userError "resolution proof")
    let maxWidth := t.foldl (fun k c => max k (width c)) 0
    unless n<2 || n≤4*maxWidth do throw (IO.userError "resolution width")
    IO.println s!"grid {n}x{n}: {ss.length} checked resolution steps; max distinct width {maxWidth}"
  for n in [1,2,3,4,8,16,24,32] do
    let g := Square.fastGraph n
    let rs := ParityCert.fastSquareClaims n
    let f := g.formula
    unless g.edges.length==2*n*(n-1) && rs.length==n*n &&
      rs.all (fun r => r.1.length≤4) &&
      f.all (fun c => c.length≤4) do throw (IO.userError "grid geometry")
    let start ← IO.monoMsNow
    unless ParityCert.verify g.edges.length f rs do throw (IO.userError "parity proof")
    let elapsed := (← IO.monoMsNow)-start
    IO.println s!"grid {n}x{n}: {g.edges.length} variables, {f.length} clauses, {rs.length} parity claims, checked in {elapsed} ms"
    (← IO.getStdout).flush
  let g := Square.graph 4
  let claims := ParityCert.squareClaims 4
  unless !ParityCert.verify g.edges.length g.formula claims.tail do
    throw (IO.userError "deleted claim accepted")
  let head := claims.head!
  let altered := (head.1,!head.2)::claims.tail
  unless !ParityCert.verify g.edges.length g.formula altered do
    throw (IO.userError "changed charge accepted")
  unless !ParityCert.verify g.edges.length g.formula.tail claims do
    throw (IO.userError "missing input clause accepted")
  -- Two inconsistent singleton equations form a valid non-graph proof.
  let f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
  unless ParityCert.verify 1 f [([0],true),([0],false)] do
    throw (IO.userError "unit conflict")
  unless !ParityCert.verify 1 [[⟨0,true⟩]] [([0],true),([0],false)] do
    throw (IO.userError "false conflict")
  IO.println "All altered certificates rejected; non-grid unit conflict accepted."
