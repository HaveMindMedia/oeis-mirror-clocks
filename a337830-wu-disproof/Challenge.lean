module
/-
Challenge.lean (TRUSTED, Mathlib-only): OEIS A337830 and the conjecture of Chai Wah Wu (Oct 07 2020)
that a(n) = 1 (mod 406) for n > 5. Since a(5) = 46353707, the conjecture says every term k > 46353707
has k % 406 = 1. `wu_A337830_false` states its negation; `k_prime` states that the counterexample used
is prime. Each statement has proof `sorry`; Solution.lean proves them.
-/
public import Mathlib

@[expose] public section

namespace A337830

/-- A337830: odd k with 6^((k-1)/2) + 1 ≡ 0 (mod k(k-1)/2). -/
def IsA337830 (k : ℕ) : Prop := k % 2 = 1 ∧ (k * (k - 1) / 2) ∣ 6 ^ ((k - 1) / 2) + 1

/-- Wu's conjecture is false: some term of A337830 above a(5) = 46353707 is not 1 mod 406. -/
theorem wu_A337830_false : ¬ ∀ k, IsA337830 k → 46353707 < k → k % 406 = 1 := by
  sorry

/-- The counterexample k = 2 * 197 * 7^42 + 1 is prime. -/
theorem k_prime : Nat.Prime 122917552020109694292724146797858563307 := by
  sorry

end A337830
