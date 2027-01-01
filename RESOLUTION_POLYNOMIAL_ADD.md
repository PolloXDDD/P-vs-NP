# Chronological polynomial addition via numbered resolution

The preceding [coefficient reduction proof](RESOLUTION_POLYNOMIAL_REDUCTION.md)
translated the modulo-two reduction of an already specified explicit
polynomial row into genuine numbered resolution. This development
connects it to the actual addition inference of the polynomial
calculus, with earlier row references and actual zero units.

## Zero concatenation

A proved polynomial row includes coverage of the zero unit for its
actual XOR output. Suppose two earlier rows have factor words xs
and ys, both outputs pinned to zero. Allocate a fresh XOR block
with neutral constant and the concatenated list xs ++ ys, using
the earlier factor wire indices directly.

Split its chain into the prefix xs and suffix ys. An actual
numbered equality proof relates the new prefix to the original
left block by the equal-constant and chain-congruence rules.
Transporting the left unit gives a zero pin for the prefix.
That pin is now the neutral starting bit for the suffix.
The same numbered equality and unit transport relates the suffix
to the original right block and yields the final zero pin.

There is no need to prove an unrestricted associative identity
relating two independently named XOR outputs. The addition rule
needs zero preservation only. Both source blocks may be identical,
have repeated factors, or be empty.

The proof uses at most

    Z(k) = 2*(2*localSteps(2,2)) + binaryRuleCost*k
           + 2*localSteps(3,2)

numbered resolution steps, where k = length(xs)+length(ys).
The original zero units are required to be covered in the real
earlier database. The algorithm never appends a new zero unit
as a gate definition or assumes it without proof.

## Fresh addition extension

A RowWires interface records an actual XOR block start and its
allocated monomial plans. Covered records the positional support
alignment and actual gate clause coverage. Proved additionally
requires the output zero unit to be covered. Earlier records that
the output and all monomial wires precede a fresh allocation start.
All properties persist in a larger checked database.

The addition construction:

1. Reuses the original operands' monomial wires in a fresh
   concatenated XOR block; no new monomial blocks are needed for
   that temporary raw row.
2. Allocates a new actual row for reduce(p ++ q).
3. Extends the shared representative registry with the new row's
   monomial plans and applies the proved coefficient-reduction
   comparison to obtain equality of the raw and reduced outputs.
4. Derives the raw zero unit by the concatenation proof and
   transports it through the separately numbered reduction equality.

Both parts are genuine checked resolution runs. Embedding preserves
earlier proof references, and chronological append preserves every
earlier row. All additional premises are only fresh ordered gate
definitions.

For mask width n, r = length(p)+length(q), and
s = length(reduce(p++q)), the new gate count is bounded by

    r+1 + (n+2)*s+1 + G(r)+G(s),

where G is the prior cubic normalization gate bound. The number of
numbered resolution instructions is at most

    Z(r)+polynomialCompareCost(n,r,s)+localSteps(3,2).

Since s ≤ r, both bounds also have uniform versions with s replaced by r.
The returned reduced row has its actual gate coverage, alignment,
derived zero unit, and earlier-wire property for subsequent steps.
No global satisfiability or semantic equality premise is added.

## Actual chronological step

RowTable ties each prior polynomial row at index i to a proved
circuit row at the identical index. It requires equal table lengths,
fixed-width source masks and a valid earlier row for each real
lookup. A successful actual

    BooleanPolynomial.Calculus.next n d f rows (.add i j)

returns reduce(p ++ q), with p,q obtained from the actual source
row indices. simulate_add_step uses those references and preserves
the whole table when adding the freshly proved result. The same
source index may be supplied twice. The actual source degree
checker remains in control; no additional source step is accepted.

This proves a local simulation of the actual addition rule into
extended resolution, with explicit structural bounds in the input
and output row lengths. Variable and complement multiplication,
input clause-falsity rows, final refutation, full replay and actual
target proof bit length remain to be connected. The theorem does not
assert efficient proof search or establish a P vs NP solution.

## Verification

The regression uses two three-variable rows x+y and x+z with
independently allocated original gates and given earlier zero units.
The addition step returns y+z. Lean kernel-instantiates the fully
allocated chronological proof, as well as an addition using the
same earlier reference twice (which returns the empty polynomial).
The empty-row kernel instance uses only three neutral constant gates.
Invalid references and an insufficient source degree cap are rejected.
The concrete old and raw/reduced row circuits use 26 base gates.
All eight assignments agree with the actual polynomial evaluation,
including the two assignments compatible with both old zero units.
The alias addition cancels on all eight assignments.

The tests evaluate the actual base gate circuits and check the
theorems for the full fresh extension and numbered proof existence;
they do not claim to have executed the full nonconstructive proof
witnesses.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionPolynomialAdd.lean
~~~
