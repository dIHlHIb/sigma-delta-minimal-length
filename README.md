# One extra tap in one-bit sigma–delta feedback

**dIHlHIb** · [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checker](check.py) · [Citation](CITATION.cff)

A one-bit sigma–delta filter turns each input sample into +1 or −1 and uses past errors to guide the next choice. Each past error it uses is counted as one tap. This package shows when one extra tap can shorten how far back the filter must look while keeping the error within ±1 for every allowed input, starting from zero. The program gives a five-tap design for every delay budget of 79 samples or more.

## Prior work and scope

[Güntürk (2003)](https://doi.org/10.1002/cpa.3044) developed sparse feedback for exponential accuracy.
[Deift, Güntürk and Krahmer (2011), equations (25)–(35)](https://arxiv.org/pdf/1001.5079#page=8)
give the recursion, a sufficient norm test, the minimum tap count, interpolation weights and a product formula for the integrated kernel norm. Their Theorem 4.1 optimizes the relaxed product. They credit the 2003 paper with the weights and a quadratic support-diameter bound under the norm condition. **The full 2003 paper could not be obtained.** Priority remains provisional.

For a fixed delay budget the minimum feedback norm is a classical extrapolation problem. [Davydov and Schaback, Theorems 9 and 15](https://arxiv.org/pdf/1611.05001#page=9) imply that an optimum exists with just the minimum number of taps. [Joy, Krahmer and Lupoli, Theorem 2.6](https://arxiv.org/pdf/2605.17127#page=9) give a length improvement for bounded states with sufficiently oversampled bandlimited inputs.

Here every sample sequence with `|x[n]| ≤ A < 1` must keep every error in `[−1,1]` from zero past. The comparator outputs ±1 with either fixed convention at zero. Order at least `r ≥ 2` means that `1 − Σ h[j] z^j` has a zero of multiplicity at least `r` at 1. A tap is a nonzero real coefficient. Delay is the largest occupied positive lag.

The classical test is `A + Σ |h[j]| ≤ 2`. Starting from zero, the signs that would attain this sum can require contradictory earlier errors. An extra tap can create such a contradiction.

## What the paper proves

* **Order four.** Write `L = 4a + k` with `k ∈ {−1,0,1,2}`. For every `L ≥ 79`, five taps through delay `L` handle an interval of peaks more than `1/(4a³)` wide above the exact four-tap maximum. Four taps need exactly `L+1` there. The optimal peak gain has order `L⁻³`.
* **Order seven.** At peak `1996398962387994599879999/2000000000000000000000000`, seven taps need exactly 40,002 delays. Eight suffice at 40,000. Near full scale, one or two samples are saved, with both possibilities arbitrarily close to one.
* **Fixed order.** With `r` taps the norm benchmark is exact for sufficiently large delay. Theorem 1 gives the peak gain for `r+1` taps through order `(L−1)⁻²` with remainder `O(L⁻³)`. The quadratic coefficient is positive exactly for `r ≡ 7 (mod 12)`. Near full scale orders two and three save nothing, and every order other than seven saves at most one sample.
* **One filter.** Proposition 3 decides whether some peak strictly above its norm threshold is safe when `Σ h[j] = 1`, `h[1] > 1` and `Σ |h[j]| < 1.24`.

### Example at delay 79

Four taps reach at most `188/247`. The following five taps are safe at `18086351316/23750444315`, a gain of `478424/1250023385`.

| Lag | Feedback coefficient |
|---:|---:|
| 1 | 78921/72865 |
| 20 | −711/11210 |
| 21 | −79/1885 |
| 60 | 5293/145730 |
| 79 | −5958/422617 |

A first positive overload would require near-negative endpoints at lags 20 and 21. The older error forces the comparator bit at lag 20. That forces an earlier feedback sum close to its negative extreme. Repeating the argument forces opposite signs at the same lag 60. Section 4 quantifies the contradiction.

## Reproduce

Run this one command in the package directory with Python 3.9 or later.

```sh
python3 -B check.py
```

The standard-library program runs offline in one process and takes seconds. It expands 16 polynomial inequalities with integer coefficients to certify the entire fourth-order family. It computes the finite order-seven comparisons with rational arithmetic. The exact tests also cover three order-two paths, block offsets at order three, 52 fourth-order filters, 342 unordered overlap triples through degree 36 and 2,059 small signed supports. These last tests are finite checks. The general trajectory and asymptotic proofs are in the paper.

To get different coefficients or apply the fixed-filter test, use Python in this directory.

```python
from check import design, improves_norm

four_tap_max, safe_peak, h = design(100)
print(four_tap_max, safe_peak, h)
print(improves_norm(h))
```

The test accepts a dictionary from positive integer lags to nonzero integers or `fractions.Fraction` weights. It tests improvement over that filter's threshold. It does not calculate its maximum peak. To rebuild the PDF, run `pdflatex paper.tex` twice with Latin Modern and AMS fonts installed.

## Partial Lean proof

Lean proves safety for all real inputs at the three stated peaks for delays 79, 40,000 and 40,002. For every integer delay L ≥ 79 it also proves that the paper's five-tap filter is safe at the constructed peak A′, that its moments of degree one to three vanish, and that A′ lies strictly between 2 − M_L + 1/(4a³) and 2 − M_(L+1). Here M_L stands for the paper's explicit formula. Four taps through delay L are proved safe at 2 − M_L, and four taps through L+1 at A′. Lean also proves that every list of rational taps at lags 1 to L with these moments has absolute sum at least M_L. The proofs cover all times and permit either sign at a tie. A′ is not claimed to be the largest safe five-tap peak. [Lean notes](lean/README.md) explain the real model and worked examples.

Lean also proves the moment-to-order implication for every order, for polynomials with rational coefficients written over a common denominator, using formal derivatives at one. It checks the orders directly on the three fixed feedback recursions and gives the four-moment implication for the family. A separate argument excludes fewer than r rational taps with the r prescribed moments. See [Taylor](lean/Taylor.lean) and [TaylorChecks](lean/TaylorChecks.lean). [TaylorDual](lean/TaylorDual.lean) proves that the classical norm test fails at the stated order-seven peak for every rational filter satisfying the seven moments through delay 40,001. This holds for any number of taps, including the safe eight-tap example. These additions were AI-made and have had no human review.

The four- and seven-tap exclusions at shorter delays for arbitrary real taps are still outside Lean. No claimed minimum delay is formally proved. The asymptotic results and Proposition 3 also remain outside Lean. The two independent reviews of the proofs described below concerned the original work.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. See
[STATUS.md](STATUS.md) for the statement comparison.

## Limits and review

There is no matching eight-tap lower bound at the finite example. The exact five-tap optimum remains open in general. The asymptotic constants fix the order and the cutoff in Corollary 2 leaves a shrinking interval undecided. The results give no unrestricted-tap optimum. Exceeding the error cap need not imply divergence.

Proofs, programs and text were produced with heavy use of AI systems. An independent AI review re-derived the proofs and checked the finite calculations with separate code. A second AI review re-derived and tested the order-two reset and corrected the input sign in Section 5. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

Code is under MIT. The paper and explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
