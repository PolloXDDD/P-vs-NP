import PvsNP.AffineFourierMemoRepeat
open PvsNP PvsNP.CNF ParityProjection Affine Fourier

def mask (n i : Nat) : Bits := (List.range n).map (·==i)
def lit (n i : Nat) : FormLiteral := ((mask n i,false),true)
def grid (side : Nat) : FormCNF :=
  let n := side*side
  (List.range n).flatMap fun i =>
    (if i%side+1<side then [[lit n i,lit n (i+1)]] else [])++
    (if i+side<n then [[lit n i,lit n (i+side)]] else [])
def main : IO Unit := do
  for (s,expected) in [(5,1050624),(6,3538944),(8,4588568576)] do
    let t := balancedTree (grid s)
    let q := recursiveProfile t.nodes (s*s) t
    unless q==expected do throw (IO.userError "static profile regression")
    IO.println s!"grid {s}: clauses={t.flatten.length}, static query charge={q}, full cube={2^(s*s)}"
