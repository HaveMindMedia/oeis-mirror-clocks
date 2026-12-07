# The fixed points of OEIS A097155, settled with mirror clocks

[OEIS A097155](https://oeis.org/A097155) (Jason Earls, 2004): f(x) = reverse(x) - maxdigit(x) in base 10.
The entry says: "It is conjectured that 0 and 89 are the only fixed points of f."

This project proves it in Lean 4 with Mathlib. 0 and 89 are the only fixed points.

## What is proven

Here reverse(x) is the mirror of x, its digits read the other way round (leading zeros of the turned
number drop off, so reverse(120) = 21), and maxDigit(x) is the largest digit (0 for x = 0).

- `A097155.mirror_fixed_points`: `reverse x = x + maxDigit x ↔ x = 0 ∨ x = 89`, for every natural x.
- `A097155.earls_A097155`: `f x = x ↔ x = 0 ∨ x = 89`, with `f x = reverse x - maxDigit x`.

The second is the conjecture word for word. Lean's natural subtraction stops at 0, but that changes
nothing here: for x > 0, f(x) = x can only happen with reverse(x) = x + maxdigit(x).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## The proof (Turaq Rayn-McLean's mirror clocks)

Say the mirror of x is x + m, m the largest digit, x > 0.

1. Clock 9. On the clock of 9 the base 10 is 1, so the mirror of x reads the same as x.
   So 9 divides m. The largest digit is between 1 and 9, so m = 9 and the mirror is x + 9.
2. The two ends. Write the digits of x from the bottom as b, a middle block of k digits, then a on top.
   x is b + 10 * (middle) + 10^(k+1) * a, and its mirror is a + 10 * (middle mirrored) + 10^(k+1) * b.
   On the clock of 10 only the bottom digits count: a = b + 9, so b = a + 1, or b = 0 and a = 9.
   b = 0, a = 9 puts the mirror 9 * 10^(k+1) - 9 below x + 9, more than the middle can make up.
   b = a + 1 leaves (middle mirrored) + 10^k = (middle) + 1 with both middles below 10^k, so the
   mirrored middle is 0 and the middle is 10^k - 1. A mirrored middle of 0 means every middle digit
   is 0, so the middle is 0 too and 10^k = 1: there is no middle at all.
3. Two digits, b = a + 1 and largest digit 9: b = 9, a = 8, x = 89. One digit fails at once (the mirror
   of a single digit is itself, not itself + 9).

The scout's sketch also used the clock of 11 for odd lengths; the two-ends step covers every length,
so the Lean proof does not need it.

## Files and checking

- Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`, Lean module system.
- `Challenge.lean` states the definitions and the two theorems; `Solution.lean` proves them (imports
  Mathlib only); `comparator.json` selects them. Checked by leanprover/comparator on the Lean kernel
  and nanoda (`comparator-log_v1.0_11-30-2026.txt`; run locally on macOS without the landrun sandbox).
- Metadata and plain-language statements: `formalization.yaml`.
- Build: `lake exe cache get && lake build`.

## Credits

Method and mirror clocks: Turaq Rayn-McLean. Lean proof written with Claude (Anthropic) under his direction.

Licence: MIT (`LICENSE`).
