# From real signals to a delay bound

Run `sh check.sh` from the parent directory with Lean 4.19.0 on PATH or set LEAN to its absolute executable path. The checker uses Python 3, builds one module at a time in a fresh directory, and compares all dependency reports with [AXIOMS.txt](AXIOMS.txt). Only Lean and Std are needed for the proofs.

## Which real numbers and inequalities?

[Real](Real.lean) uses regular Cauchy names. At each positive integer scale s the value is represented by an integer divided by s. A refinement by r changes that approximation by at most 1/s. The common grid st therefore gives intersecting enclosures at s and t. The function `NN f` says the limit of f(s)/s is nonnegative. For every k > 0, all multiples of some positive d must have value at least −1/k. Equality to zero uses both signs. This definition is applied to the linear forms themselves, including the numerator of the exact recursion. The grid is ordered by divisibility, and the enclosures shrink to zero width.

[Cuts](Cuts.lean) constructs such a name for *every* Dedekind cut with closed lower side by taking integer floors on each grid. `Cut.recover` recovers membership of every rational using the limit comparison. [Rational](Rational.lean) gives explicit names for fractions. These models avoid any dependency on a real number library.

`Exact` fixes the zero past and compares the raw input with zero using the bit selected at each time. Either sign can be taken at a tie. `roundNN` uses a finer grid to convert a limit inequality into a one-sided integer bound. `toRun` derives the error allowances of [Model](Model.lean) using a proved bound on the tap contributions. `transfer` converts the bounds for every scale back to real inequalities.

## Filters and examples

* Five, Seven and Eight prove the integer safety results at delays 79, 40002 and 40000. Checks links their moments to the recursion and gives the earlier sampled example at 79. Signals proves the three real results and gives all three exact runs. The error alternates between −1/2 and 1/2 with opposite output sign. The input is determined by the recursion.
* Family proves the two backward steps from a hypothetical overload. The allowance for integer samples is carried through both steps, including equality in the two certificate inequalities. The last two targets collide at the same index. Good lists the numerical conditions, and Window derives them for the construction.
* Poly proves soundness of coefficient convolution, positivity and equality tests. Design writes the two Lagrange interpolants over Vandermonde products and combines them in shares 3/5 and 2/5. It uses x = a−20 and i = k+1. Case0 through Case3 check the polynomials by kernel reduction. There is no table of assumed signs.
* Window selects the smaller increment by cross multiplication. Its Interval uses M/B for the displayed cubic evaluated at zero. Delays proves the moments directly on the feedback and packages the safety and interval results in `Design.everyDelay`. The example `delay79` checks both fractions. Witness gives an exact run at every constructed peak.
* Benchmark and FourSafe check the four-tap interpolation weights, norm, moments and safety at 2−M/B, also for the successor delay. Cubic factors the dual polynomial on the grid, proves the norm lower bound for arbitrary rational tap lists with the four moments, and checks the equality example at delay 79. Peaks compares bounds with independent rational denominators and gives the two endpoint safety results.

The four-tap exclusion and the optimization and asymptotic results listed in [STATUS](../STATUS.md) remain paper arguments.

Author dIHlHIb. AI systems contributed to these proofs and text. No human expert or journal has reviewed the work.
