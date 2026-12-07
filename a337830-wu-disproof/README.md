# A counterexample to Wu's conjecture on OEIS A337830

[OEIS A337830](https://oeis.org/A337830): odd integers k such that 6^((k-1)/2) + 1 == 0 (mod k*(k-1)/2).

The entry's comment: "Conjecture: a(n) == 1 mod 406 for n > 5. - Chai Wah Wu, Oct 07 2020". Since a(5) = 46353707, this says every term k > 46353707 has k == 1 (mod 406).

The conjecture is false. Let m = 197 * 7^42 and

k = 2m + 1 = 122917552020109694292724146797858563307.

Then k*m = k(k-1)/2 divides 6^m + 1, so k is in A337830; k > 46353707; and k == 337 (mod 406). k is prime.

## What is proven

- `A337830.wu_A337830_false`: `¬ ∀ k, IsA337830 k → 46353707 < k → k % 406 = 1`.
- `A337830.k_prime`: `Nat.Prime 122917552020109694292724146797858563307`.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Proof

Why it works: 6 = 7 - 1 gives 7^43 | 6^m + 1; the order of 6 mod 197 is 14, so 197 | 6^m + 1; k is prime with (6/k) = -1, so k | 6^m + 1.

In Lean the congruence 6^m mod k*m = k*m - 1 is checked at once by a binary modular power `powMod` (structural recursion on 128 steps), proved equal to `b ^ e % n` by induction (`powMod_eq`) and evaluated by the kernel (`decide +kernel`). Primality uses Mathlib's `lucas_primality` with witness 6 and k - 1 = 2 * 7^42 * 197, its power checks done by the same `powMod`.

## Files and checking

- Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`, Lean module system.
- `Challenge.lean` states `IsA337830` and the two compared theorems; `Solution.lean` proves them (imports Mathlib only); `comparator.json` selects them. Checked by [leanprover/comparator](https://github.com/leanprover/comparator) on the Lean kernel and nanoda (`comparator-log_v1.0_11-30-2026.txt`).
- Metadata and plain-language statements: `formalization.yaml`.
- Build: `lake exe cache get && lake build`.

## Credits

Turaq Rayn-McLean. Lean proof written with Claude (Anthropic) under his direction.

Licence: MIT (`LICENSE`).
