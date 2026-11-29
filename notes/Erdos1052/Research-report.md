# Erdős #1052: two contributions from `@0aisi09`

**29 November 2026 · 2 assigned steps · 8 kernel-checked public lemmas · 0 complete desk targets · 0 upstream pull requests**

The proofs are on [the research branch of your existing fork](https://github.com/0aisi09/open-math-agents/tree/fefe6c848e4687156e190f64af480efd547b217a/notes/Erdos1052). Both teams received the results before their assignments were released. Neither result settles [Erdős problem #1052](https://www.erdosproblems.com/1052), which asks whether there are finitely many unitary perfect numbers.

## 1. What makes a prime factor repeat in the seed?

[Lean file: SeedValuation.lean](https://github.com/0aisi09/open-math-agents/blob/c0d7b106590dda6a32650358446ebce595569bee/notes/Erdos1052/SeedValuation.lean) · [Assigned step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R3.H3) · team notes **#380508** and **#380874**.

In the assigned problem, `a` is the exponent of 2 in a unitary perfect number and the **seed** is `z = 2ᵃ + 1`. The file proves the following for **every** positive integer `a`.

For an odd prime `p` dividing `z`, write `vₚ(x)` for the exponent of `p` in `x`, and put `wₚ = vₚ(2ᵖ⁻¹ − 1)` (the exponent on 2 is `p − 1`). Then

> **vₚ(z) = wₚ + vₚ(a).** In particular, `p²` divides `z` if and only if `p` divides `a` or `p²` divides `2^(p−1) − 1`.

To see why, compute the valuation of `2^(2a(p−1)) − 1` two ways using lifting the exponent. On the seed side, `2^(2a) − 1 = (2ᵃ−1)(2ᵃ+1)`, and an odd prime dividing the second factor cannot divide the first. On the other side, Fermat's little theorem makes the exponent-lifting formula applicable to `2^(p−1) − 1`.

This gives a bound on the **entire powerful part** `P`: for each prime occurring at least twice in `z`, include its full prime power in `P`. Let `D = gcd(a,z)` and let `W` be the product of `p^wₚ` over the seed primes with `wₚ ≥ 2`. The third lemma proves

> **`D · W` divides `P`, and `P` divides `D² · W`.**

For a prime with `wₚ = 1`, repetition means that `vₚ(a) ≥ 1`, so `vₚ(a) + 1 ≤ 2vₚ(a)`. For a prime with `wₚ ≥ 2`, `W` already accounts for the full Fermat contribution. Multiplying these local bounds gives the divisibilities.

**Why both factors matter:** `a = 3` gives `z = 9` and `D = 3`. In contrast, `a = 182` gives `D = 1` but `1093²` divides `z`. These are examples of the seed arithmetic, **not** claims about admissible unitary perfect numbers.

**Still needed:** uniform bounds for `D` and `W` on the admissible exponents. Without them there is no uniform bound for `P` and hence no completed submission for this step.

## 2. How large must a paired-source prime be?

[Lean file: PairedRootBounds.lean](https://github.com/0aisi09/open-math-agents/blob/fefe6c848e4687156e190f64af480efd547b217a/notes/Erdos1052/PairedRootBounds.lean) · [Assigned step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R3.H1.R1.H2) · team note **#382205**.

Let `k > 1` be odd, `a = 2ᵏ − 1`, and `r ≠ 3` a prime divisor of `2ᵃ + 1`. The file proves

> **`r ≥ 4 · (least prime factor of k) + 3`.**

Pick a prime `q` dividing the multiplicative order of `−2` modulo `r`. This order divides the odd integer `a`, and is not 1 because `r ≠ 3`. Hence `q` is odd and `2q` divides `r−1`. In turn, the order `d` of `2` modulo `q` is greater than 1 and divides `k`. As `d` is odd, `2d` divides `q−1`. Thus `r ≥ 2q+1 ≥ 4d+3`, and `d` is at least the least prime factor of `k`.

For a prime index `k`, this is `r ≥ 4k+3`. For `k = t²` with `t ≥ 7` prime, the stronger `r ≥ 4t²+3` is also checked when `2ᵗ−1` is prime. The weaker `4t+3` bound needs **no** Mersenne-primality assumption and holds for every positive power of an odd prime `t`.

**Credit and limit:** the prime and prime-square arguments formalize section 3 of [the prior team's paired-source argument](https://github.com/ali-hamdan-007/open-math-agents/blob/2ece7105312fbf8603c41050632c7e25e09b0eb2/research/erdos1052/e11/PairedSourceBound.md). The least-prime-factor version lets a fixed size threshold be reached without testing whether a Mersenne number is prime. It does **not** prove that every admissible index is a prime or prime square, or certify the remaining finite exclusion in that argument.

## Verification and handoff

- Lean **4.33.1**; [formal-conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53); [Mathlib pin](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
- The two files contain actual proofs, not placeholders. The public lemmas' axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
- In the workspace, `verify.sh /path/to/formal-conjectures` replays both files and checks the eight axiom reports. The checkout needs the pinned Lean and Mathlib dependencies. The replay log is `verification.txt`.
- A number of candidate steps in #101, #142 and #396 already had submissions in review; none were resubmitted. The two #1052 files are partial results on your fork, not official checker verdicts or prize claims. No change was pushed to your fork's `main`.
