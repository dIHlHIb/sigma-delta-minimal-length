# Partial Lean proof

| Claim of the README and paper | Coverage |
|---|---|
| Five taps through delay 79 are safe at peak 18086351316/23750444315 | **PROVED in part** by `Sigma.Five.safeAt79` in [Five.lean](lean/Five.lean): all times and inputs, for integer samples at every scale. The passage from real signals is outside Lean |
| Eight taps through delay 40,000 are safe at peak 1996398962387994599879999/2000000000000000000000000 | **PROVED in part** by `Sigma.Eight.safeAt40000` in [Eight.lean](lean/Eight.lean), in the same sense |
| Seven taps through delay 40,002 are safe at that peak | **PROVED in part** by `Sigma.Seven.safeAt40002` in [Seven.lean](lean/Seven.lean), in the same sense |
| These filters have order at least four, seven and seven | **PROVED in part** by the three theorems `order` and `sameTaps`: the coefficients sum to one and the moments of degree 1 to 3, respectively 1 to 6, vanish. That this means a multiple zero at 1 is not in Lean |
| Four taps reach at most 188/247 at delay 79, and need delay 80 at the higher peak | **NOT covered** |
| Seven taps need 40,002 delays | **NOT covered**. Only sufficiency of 40,002 is |
| Five taps for every L ≥ 79, the width of the peak interval, the order L⁻³ of the gain | **NOT covered** |
| Theorem 1, the asymptotic results for fixed order, savings near full scale | **NOT covered** |
| Proposition 3, the test for a given filter | **NOT covered** |

## Reading the statements

* All tap values of a filter are written over one common denominator `den`. `feedback v j` is the numerator of Σ h[k]·v[j−k] and `peak/den` is the input bound A. The displayed values equal those computed by [check.py](check.py).
* A signal is given by an integer v j s for every time j and every positive scale s. It stands for the real number v[j], and floor(s·v[j]) is the intended sample. `Precise` says that samples at the scales s and r·s agree up to r.
* `Run D A w x v q` says that v is zero at negative times, that the input samples are at most A/D times s in size up to one unit, and that q records the bits. The comparison and the recursion v[j] = x[j] + Σ h[k]·v[j−k] − q[j] hold up to 5·D after multiplication by D·s. For exact real signals, rounding costs less than this. At a tie both bits are allowed.
* `Safe` says that in every such run all samples satisfy −s−1 ≤ v j s ≤ s+1 for every s. For a real error this forces −1 ≤ v[j] ≤ 1, by letting s grow. There is no cutoff in time.
* Two short steps therefore remain outside Lean: that real signals give a `Run`, and that the bounds at all scales give the bound on the real error.
* `moment d` is the numerator of Σ h[k]·k^d. `sameTaps` in [Checks.lean](lean/Checks.lean) proves that it uses the same taps as the recursion.
* Checks.lean also gives an explicit run for the five-tap filter, with alternating bits and errors of size one half. So the hypotheses can hold together. There is no such example for the other two filters.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds in a fresh temporary directory with the installed standard library and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded.

The theorems use only `propext`, `Classical.choice` and `Quot.sound`. None uses native evaluation.

As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
