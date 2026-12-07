module
/-
Challenge.lean (TRUSTED, Mathlib-only): OEIS A046385, smallest palindrome with exactly n palindromic
prime factors (counted with multiplicity), and no other prime factors. The entry lists a(0)..a(13),
and Hugo Pfoertner (Aug 13 2019) adds a(15), a(16), a(20) with the conjecture "The sequence is finite
and has no other terms than those shown here." So the conjecture says: if a palindrome has exactly n
prime factors, all palindromes, then n is in {0, ..., 13, 15, 16, 20}. `pfoertner_A046385_false`
states its negation; `a046385_eighteen` states a second instance, n = 18. Each statement has proof
`sorry`; Solution.lean proves them.
-/
public import Mathlib

@[expose] public section

namespace A046385

/-- n is a palindrome in base 10. -/
def IsPal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- P is a palindrome with exactly n prime factors counted with multiplicity, all palindromes. -/
def IsPalPrimeProduct (n P : ℕ) : Prop :=
  IsPal P ∧ P.primeFactorsList.length = n ∧ ∀ p ∈ P.primeFactorsList, IsPal p

/-- Pfoertner's conjecture on A046385 is false: some n outside {0, ..., 13, 15, 16, 20} has a
palindrome with exactly n palindromic prime factors and no other prime factors. -/
theorem pfoertner_A046385_false :
    ¬ ∀ n P, IsPalPrimeProduct n P → n ≤ 13 ∨ n = 15 ∨ n = 16 ∨ n = 20 := by
  sorry

/-- 4648913231323198464 is a palindrome with exactly 18 palindromic prime factors. -/
theorem a046385_eighteen : IsPalPrimeProduct 18 4648913231323198464 := by
  sorry

end A046385
