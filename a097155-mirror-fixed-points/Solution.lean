module
/-
Solution.lean (UNTRUSTED): the statements of Challenge.lean, verbatim, with proofs.

Method (Turaq Rayn-McLean): mirror clocks. The mirror of x reads the digits of x the other way
round. Suppose mirror(x) = x + m, m the largest digit, x > 0.
* Clock 9: on the clock of 9 the base 10 is 1, so the mirror keeps the reading of x:
  mirror(x) = x on clock 9. Then 9 divides m, and 0 < m <= 9 gives m = 9: mirror(x) = x + 9.
* The two ends: write the digits of x (lowest first) as b, middle M (k digits), a. Then
  x      = b + 10 * M + 10^(k+1) * a,
  mirror = a + 10 * M' + 10^(k+1) * b,   M' the middle read in its mirror.
  On clock 10 the bottom digits give a - b = 9 (mod 10), so b = a + 1 or (b, a) = (0, 9).
  The second puts the mirror 9 * 10^(k+1) - 9 below x + 9, out of reach for the middle.
  The first leaves 10^k + M' = M + 1, and M, M' < 10^k, so M' = 0 and M = 10^k - 1.
  M' = 0 means every middle digit is 0, so M = 0 and 10^k = 1: there is no middle.
* Two digits, b = a + 1 and largest digit 9: b = 9, a = 8, x = 89.
No sorry, no native_decide.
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

lemma le_foldr_max (L : List ℕ) : ∀ d ∈ L, d ≤ L.foldr max 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro d hd
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hd with rfl | h
    · exact le_max_left _ _
    · exact (ih d h).trans (le_max_right _ _)

lemma foldr_max_le (L : List ℕ) (c : ℕ) (h : ∀ d ∈ L, d ≤ c) : L.foldr max 0 ≤ c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun d hd => h d (by simp [hd]))

lemma ofDigits_eq_zero (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.ofDigits_cons, ih]

/-- Clock 9: the mirror reads the same as the number on the clock of 9. -/
lemma clock_nine (L : List ℕ) : Nat.ofDigits 10 L.reverse % 9 = Nat.ofDigits 10 L % 9 := by
  have h1 := Nat.ofDigits_modEq 10 9 L
  have h2 := Nat.ofDigits_modEq 10 9 L.reverse
  norm_num [Nat.ofDigits_one, List.sum_reverse] at h1 h2
  exact h2.trans h1.symm

/-- The two ends of a digit list b :: M ++ [a], read at 10. -/
lemma two_ends (b a : ℕ) (M : List ℕ) :
    Nat.ofDigits 10 (b :: (M ++ [a])) = b + 10 * (Nat.ofDigits 10 M + 10 ^ M.length * a) := by
  simp [Nat.ofDigits_cons, Nat.ofDigits_append]

theorem mirror_fixed_points (x : ℕ) : reverse x = x + maxDigit x ↔ x = 0 ∨ x = 89 := by
  constructor
  swap
  · rintro (rfl | rfl)
    · simp [reverse, maxDigit]
    · norm_num [reverse, maxDigit, Nat.ofDigits]
  intro h
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  unfold reverse maxDigit at h
  set L := Nat.digits 10 x with hL
  have hxL : Nat.ofDigits 10 L = x := Nat.ofDigits_digits 10 x
  have hdig : ∀ d ∈ L, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  set m := L.foldr max 0 with hm
  have hm9 : m ≤ 9 := foldr_max_le L 9 fun d hd => by have := hdig d hd; omega
  have hm0 : m ≠ 0 := by
    intro h0
    apply hx
    rw [← hxL, ofDigits_eq_zero]
    intro d hd
    have := le_foldr_max L d hd
    omega
  -- clock 9
  have hc := clock_nine L
  rw [h, hxL] at hc
  have hm_eq : m = 9 := by omega
  -- the two ends
  have hne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hx
  obtain ⟨b, L', hbL⟩ : ∃ b L', L = b :: L' := by
    cases hc : L with
    | nil => exact absurd hc hne
    | cons b L' => exact ⟨b, L', rfl⟩
  rcases L'.eq_nil_or_concat with rfl | ⟨M, a, rfl⟩
  · -- one digit: the mirror is x itself
    rw [hbL] at h hxL
    simp [Nat.ofDigits] at h hxL
    omega
  rw [List.concat_eq_append] at hbL
  have hb : b < 10 := hdig b (by simp [hbL])
  have ha : a < 10 := hdig a (by simp [hbL])
  have hM : ∀ d ∈ M, d < 10 := fun d hd => hdig d (by simp [hbL, hd])
  have hV := Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hM
  have hR := Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) (l := M.reverse)
    (fun d hd => hM d (List.mem_reverse.1 hd))
  have hrev : (b :: (M ++ [a])).reverse = a :: (M.reverse ++ [b]) := by simp
  rw [hbL, hrev, two_ends, List.length_reverse] at h
  rw [List.length_reverse] at hR
  have hx2 := hxL
  rw [hbL, two_ends] at hx2
  set V := Nat.ofDigits 10 M
  set R := Nat.ofDigits 10 M.reverse
  set Q := 10 ^ M.length with hQ
  have key : b = a + 1 ∧ R = 0 ∧ V + 1 = Q := by
    interval_cases a <;> interval_cases b <;> omega
  obtain ⟨hba, hR0, hVQ⟩ := key
  have hV0 : V = 0 := by
    rw [ofDigits_eq_zero] at hR0 ⊢
    exact fun d hd => hR0 d (List.mem_reverse.2 hd)
  have hMnil : M = [] := by
    have : M.length = 0 := by
      have hQ1 : (10 : ℕ) ^ M.length = 1 := by omega
      simpa using hQ1
    exact List.eq_nil_of_length_eq_zero this
  subst hMnil
  have hQ1 : Q = 1 := by simp [hQ]
  rw [hbL] at hm
  simp at hm
  rw [hQ1] at hx2
  omega

theorem earls_A097155 (x : ℕ) : f x = x ↔ x = 0 ∨ x = 89 := by
  rw [← mirror_fixed_points, f]
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx; simp [reverse, maxDigit]
    · omega
  · intro h; omega

end A097155
