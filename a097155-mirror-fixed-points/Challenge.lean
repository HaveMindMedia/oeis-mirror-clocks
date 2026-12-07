module
/-
Challenge.lean (TRUSTED, Mathlib-only): OEIS A097155 (Jason Earls, 2004) and its comment
"It is conjectured that 0 and 89 are the only fixed points of f", f(x) = reverse(x) - maxdigit(x),
in base 10. Each statement has proof `sorry`; Solution.lean proves them.
-/
public import Mathlib

@[expose] public section

namespace A097155

/-- The mirror of x: its base-10 digits read the other way round. Leading zeros of the turned
number drop off (reverse 120 = 21), as in the OEIS entry. -/
def reverse (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

/-- The largest base-10 digit of x (0 for x = 0, which has no digits). -/
def maxDigit (x : ℕ) : ℕ := (Nat.digits 10 x).foldr max 0

/-- The map of A097155: f(x) = reverse(x) - maxdigit(x). Natural subtraction: if
reverse(x) < maxdigit(x) the value is 0 (this only matters for checking f(x) = x, see below). -/
def f (x : ℕ) : ℕ := reverse x - maxDigit x

/-- Fixed points, stated without subtraction: reverse(x) = x + maxdigit(x) holds exactly for
x = 0 and x = 89. -/
theorem mirror_fixed_points (x : ℕ) : reverse x = x + maxDigit x ↔ x = 0 ∨ x = 89 := by
  sorry

/-- The conjecture as posed: f(x) = x exactly for x = 0 and x = 89. With natural subtraction,
f(x) = x for x > 0 means reverse(x) = x + maxdigit(x), so nothing is gained or lost by the cut-off
at 0. -/
theorem earls_A097155 (x : ℕ) : f x = x ↔ x = 0 ∨ x = 89 := by
  sorry

end A097155
