# Partial Lean proof

| Claim of the README and paper | Coverage |
|---|---|
| Five taps through delay 79 are safe at peak 18086351316/23750444315 | **PROVED** by `Sigma.Five.real79` in [Signals](lean/Signals.lean) using `Sigma.Five.safeAt79` in [Five](lean/Five.lean) at every scale |
| Eight taps through delay 40,000 are safe at peak 1996398962387994599879999/2000000000000000000000000 | **PROVED** by `Sigma.Eight.real40000` in [Signals](lean/Signals.lean) using `Sigma.Eight.safeAt40000` in [Eight](lean/Eight.lean) |
| Seven taps through delay 40,002 are safe at that peak | **PROVED** by `Sigma.Seven.real40002` in [Signals](lean/Signals.lean) using `Sigma.Seven.safeAt40002` in [Seven](lean/Seven.lean) |
| These filters have order at least four, seven and seven | **PROVED** by `Sigma.Order.examples` using the formal derivatives at one. Theorems `order` and `sameTaps` give the moment checks |
| Four taps reach at most 188/247 at delay 79, and need delay 80 at the higher peak | **PROVED in part**. The four-tap constructions and their sufficiency are checked, including 188/247. Necessity is open in Lean |
| Seven taps need 40,002 delays | **PROVED in part**. Sufficiency at 40,002 and failure of the norm test for rational filters through 40,001 are proved. The trajectory exclusion remains open |
| Five taps for every L ≥ 79, the width of the peak interval, the order L⁻³ of the gain | **PROVED in part**. The explicit five-tap safety, moments and two strict window inequalities relative to the paper’s formulas are checked. The optimality of the four-tap benchmark and the asymptotic upper bound are outside Lean |
| Remaining parts of Theorem 1, the asymptotic results for fixed order, savings near full scale | **NOT covered** |
| Proposition 3, the test for a given filter | **NOT covered** |

## Reading the statements

* All tap values of a filter are written over one common denominator `den`. `feedback v j` is the numerator of Σ h[k]·v[j−k] and `peak/den` is the input bound A. The displayed values equal those computed by [check.py](check.py).
* A signal is given by an integer v j s for every time j and every positive scale s. It stands for the real number v[j], and floor(s·v[j]) is the intended sample. `Precise` says that samples at the scales s and r·s agree up to r.
* `Run D A w x v q` says that v is zero at negative times, that the input samples are at most A/D times s in size up to one unit, and that q records the bits. The comparison and the recursion v[j] = x[j] + Σ h[k]·v[j−k] − q[j] hold up to 5·D after multiplication by D·s. For exact real signals, rounding costs less than this. At a tie both bits are allowed.
* `Safe` says that in every such run all samples satisfy −s−1 ≤ v j s ≤ s+1 for every s. For a real error this forces −1 ≤ v[j] ≤ 1, by letting s grow. There is no cutoff in time.
* Both transfer steps are now in Lean. `toRun` converts exact signals to a `Run` and `transfer` uses safety at all scales to give the real error bound. See [Real](lean/Real.lean), [Cuts](lean/Cuts.lean) and the [module notes](lean/README.md).
* `moment d` is the numerator of Σ h[k]·k^d. `sameTaps` in [Checks.lean](lean/Checks.lean) proves that it uses the same taps as the recursion.
* Checks.lean also gives an explicit run for the five-tap filter, with alternating bits and errors of size one half. So the hypotheses can hold together. The new proofs supply exact examples for all three filters and both delay constructions.

## General delays

The unchanged paper’s finite certificate includes the polynomial calculations in check.py. Lean now independently verifies both inequalities for both increments in each residue class, plus signs and moments. `Design.everyDelay` covers all integer L ≥ 79 with i = (L+1) mod 4, x = ⌊(L+1)/4⌋−20. It proves safety at the exact constructed A′, including the smaller of the two candidate increments. `Design.interval` checks

    2 − M_L + 1/(4a³) < A′ < 2 − M_(L+1)

where M here denotes the explicit cubic value (M/B in the code). `Design.benchmark` proves four-tap sufficiency at 2 − M, and `Design.endpoints` applies the two filters at the lower endpoint and at A′ respectively. The raw moment identities are checked directly on the feedback. `Design.cubicGrid` verifies the displayed dual cubic on every grid point. `Design.minimumNorm` proves the matching norm lower bound for lists of rational taps with those moments at lags 1 to L. Taylor derives the polynomial zero multiplicity from moments. General linear programming duality and the reachability argument excluding all four-tap competitors remain outside Lean. The seven-tap necessity proof is also outside Lean. No asymptotic or optimality claim follows from these verified constructions alone.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds in a fresh temporary directory with the installed standard library and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded.

The theorems use only `propext`, `Classical.choice` and `Quot.sound`. None uses native evaluation.

The original independent reviews predate these additions. An independent AI reader compared the added Lean statements with the text. As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
