# A counterexample to Pfoertner's conjecture on OEIS A046385

[OEIS A046385](https://oeis.org/A046385): smallest palindrome with exactly n palindromic prime factors (counted with multiplicity), and no other prime factors.

The entry lists a(0) to a(13) and carries the comment: "There are 3 more known terms: a(15)=405504, a(16)=40955904, a(20)=677707776. Any other terms would have at least 18 decimal digits. Conjecture: The sequence is finite and has no other terms than those shown here. - Hugo Pfoertner, Aug 13 2019".

The conjecture is false:

- 2703804314134083072 = 2^9 * 3 * 11^2 * 1884881 * 7718177 is a palindrome with exactly 14 prime factors, all palindromes.
- 4648913231323198464 = 2^10 * 3^4 * 11 * 757 * 919 * 7324237 is a palindrome with exactly 18 prime factors, all palindromes.

Both were found by a search that builds every palindrome of up to 20 digits by mirroring its half and factors each one. In that search they are the smallest for n = 14 and n = 18, so a(14) = 2703804314134083072 and a(18) = 4648913231323198464. That minimality is a search result; the Lean files prove existence only, which is enough to break the conjecture.

## What is proven

- `A046385.pfoertner_A046385_false`: `¬ ∀ n P, IsPalPrimeProduct n P → n ≤ 13 ∨ n = 15 ∨ n = 16 ∨ n = 20`.
- `A046385.a046385_eighteen`: `IsPalPrimeProduct 18 4648913231323198464`.

Here `IsPal n` is `(Nat.digits 10 n).reverse = Nat.digits 10 n` and `IsPalPrimeProduct n P` is `IsPal P ∧ P.primeFactorsList.length = n ∧ ∀ p ∈ P.primeFactorsList, IsPal p`.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Proof

The explicit list of prime factors has product P (`norm_num`), each entry is prime and a palindrome (`norm_num`), and P is a palindrome (`norm_num` on `Nat.digits`). Mathlib's `Nat.primeFactorsList_unique` then says the list is a permutation of `Nat.primeFactorsList P`, which gives the length and the membership clause.

## Files and checking

- Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`, Lean module system.
- `Challenge.lean` states the definitions and the two compared theorems; `Solution.lean` proves them (imports Mathlib only); `comparator.json` selects them. Checked by [leanprover/comparator](https://github.com/leanprover/comparator) on the Lean kernel and nanoda (`comparator-log_v1.0_11-30-2026.txt`).
- Metadata and plain-language statements: `formalization.yaml`.
- Build: `lake exe cache get && lake build`.

## Credits

Turaq Rayn-McLean. Search and Lean proof written with Claude (Anthropic) under his direction.

Licence: MIT (`LICENSE`).
