# The mirror clock of 3 on OEIS A088883 and A088884

[OEIS A088883](https://oeis.org/A088883): "Primes which when concatenated with their reverse and incremented by 2 yield a new prime."
[OEIS A088884](https://oeis.org/A088884): "Primes which when concatenated with their reverse and decremented by 2 yield a new prime."

Write N = concat(p, reverse(p)), so for p = 109, N = 109901.

The entries ask three things:

- A088883: "Conjecture: All these primes are of the form 6*k + 1." (Davide Rotondo, Apr 29 2025)
- A088884: "Conjecture: except for 3, all these primes are of the form 6*k - 1." (Davide Rotondo, Apr 29 2025)
- Both: "It appears that if concat(p,reverse(p))+2 is prime, then concat(p,reverse(p))-2 is not and vice versa. This was tested for the first 60000 primes."

All three hold for every prime p. This project proves them in Lean 4 with Mathlib.

## What is proven

- `A088883.a088883_conjecture`: p prime and N + 2 prime gives `p % 6 = 1`.
- `A088883.a088884_conjecture`: p prime, p not 3, and N - 2 prime gives `p % 6 = 5`.
- `A088883.never_both`: for p prime, N + 2 and N - 2 are never both prime.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## The mirror clock of 3

Method and clocks: Turaq Rayn-McLean.

Read every number on the clock of 3. The base 10 sits at hour 1 on this clock. So a number and its mirror (its digits turned round) show the same hour: reverse(p) is at the hour of p. The shift 10^L that puts p in front is at hour 1 too. So N sits at hour 2p.

The two offsets:

- N + 2 sits at hour 2(p + 1).
- N - 2 sits at hour 2(p - 1).

A prime p above 3 is at hour 1 or hour 2.

- p at hour 2: N + 2 lands on hour 0. It is a multiple of 3 and bigger than 3, so not prime.
- p at hour 1: N - 2 lands on hour 0, so not prime.

The +2 and -2 offsets sit in opposite hours, so one of them always lands on 0. They never share a prime. p = 2 (N = 22, giving 24 and 20) and p = 3 (N = 33, giving 35 and 31) are read by hand. A prime above 3 is odd, so hour 1 means 6k + 1 and hour 2 means 6k - 1.

## Files and checking

- Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`, Lean module system.
- `Challenge.lean` defines `rev` and `concatRev` and states the three theorems; `Solution.lean` proves them (imports Mathlib only); `comparator.json` selects them.
- Checked locally by [leanprover/comparator](https://github.com/leanprover/comparator) on the Lean kernel and nanoda (`comparator-log_v1.0_11-30-2026.txt`). On macOS the landrun sandbox was swapped for a pass-through.
- The definitions give back the OEIS data of both entries exactly (p up to 7537 and 3761).
- Metadata and plain-language statements: `formalization.yaml`.
- Build: `lake exe cache get && lake build`.

## Credits

Method and clocks: Turaq Rayn-McLean. Lean proof written with Claude (Anthropic) under his direction.

Licence: MIT (`LICENSE`).
