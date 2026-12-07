module
/-
Challenge.lean (TRUSTED, Mathlib-only): OEIS A088883 and A088884 (Chuck Seggelin, Oct 21 2003),
with the conjectures of Davide Rotondo (Apr 29 2025) and the shared observation of both entries.

A088883: "Primes which when concatenated with their reverse and incremented by 2 yield a new prime."
  "Conjecture: All these primes are of the form 6*k + 1. - Davide Rotondo, Apr 29 2025"
A088884: "Primes which when concatenated with their reverse and decremented by 2 yield a new prime."
  "Conjecture: except for 3, all these primes are of the form 6*k - 1. - Davide Rotondo, Apr 29 2025"
Both: "It appears that if concat(p,reverse(p))+2 is prime, then concat(p,reverse(p))-2 is not and
  vice versa. This was tested for the first 60000 primes."

Each statement has proof `sorry`; Solution.lean proves them.
-/
public import Mathlib

@[expose] public section

namespace A088883

/-- reverse(p): the decimal digits of p read the other way round (the mirror of p). -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- concat(p, reverse(p)): the digits of p followed by the same digits in reverse order,
so p * 10^L + reverse(p) with L the number of digits of p. -/
def concatRev (p : ℕ) : ℕ := p * 10 ^ (Nat.digits 10 p).length + rev p

/-- A088883 conjecture: if p is prime and concat(p, reverse(p)) + 2 is prime, then p = 6k + 1. -/
theorem a088883_conjecture (p : ℕ) (hp : p.Prime) (h : (concatRev p + 2).Prime) :
    p % 6 = 1 := by
  sorry

/-- A088884 conjecture: if p is prime, p ≠ 3, and concat(p, reverse(p)) - 2 is prime,
then p = 6k - 1. -/
theorem a088884_conjecture (p : ℕ) (hp : p.Prime) (h : (concatRev p - 2).Prime) (h3 : p ≠ 3) :
    p % 6 = 5 := by
  sorry

/-- The shared observation: concat(p, reverse(p)) + 2 and concat(p, reverse(p)) - 2 are never
both prime. -/
theorem never_both (p : ℕ) (hp : p.Prime) :
    ¬ ((concatRev p + 2).Prime ∧ (concatRev p - 2).Prime) := by
  sorry

end A088883
