module
/-
Solution.lean (UNTRUSTED): the statements of Challenge.lean, verbatim, with proofs.

Method and clocks: Turaq Rayn-McLean. The mirror clock of 3.
On the clock of 3 the base 10 reads as 1, so a number and its mirror (its digits turned round)
show the same hour: reverse(p) = p on the clock. The place shift 10^L also reads as 1.
So N = concat(p, reverse(p)) shows hour 2p, and the two offsets show
  N + 2 at hour 2(p + 1),   N - 2 at hour 2(p - 1).
A prime p > 3 sits at hour 1 or hour 2 on the clock of 3.
  p at hour 2: N + 2 lands on hour 0, a multiple of 3 above 3, never prime.
  p at hour 1: N - 2 lands on hour 0, never prime.
The +2 and -2 offsets sit in opposite hours, so one of them always lands on 0: they never share
a prime. p = 2 and p = 3 are read by hand (N = 22, 33). The clock of 2 (p odd) then fixes 6k + 1
and 6k - 1.
No sorry, no native_decide.
-/
public import Mathlib

@[expose] public section

namespace A088883

/-- reverse(p): the decimal digits of p read the other way round (the mirror of p). -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- concat(p, reverse(p)): the digits of p followed by the same digits in reverse order,
so p * 10^L + reverse(p) with L the number of digits of p. -/
def concatRev (p : ℕ) : ℕ := p * 10 ^ (Nat.digits 10 p).length + rev p

/-- The mirror on the clock of 3: reverse(n) shows the same hour as n. -/
theorem rev_clock_three (n : ℕ) : rev n ≡ n [MOD 3] := by
  have h1 := Nat.ofDigits_modEq 10 3 (Nat.digits 10 n).reverse
  have h2 := Nat.ofDigits_modEq 10 3 (Nat.digits 10 n)
  rw [Nat.ofDigits_digits] at h2
  norm_num [Nat.ofDigits_one, List.sum_reverse] at h1 h2
  exact h1.trans h2.symm

/-- On the clock of 3, concat(p, reverse(p)) shows hour 2p. -/
theorem concatRev_clock_three (p : ℕ) : concatRev p % 3 = 2 * p % 3 := by
  have h10 : 10 ^ (Nat.digits 10 p).length ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow (Nat.digits 10 p).length
  have := (h10.mul_left p).add (rev_clock_three p)
  unfold Nat.ModEq at this
  rw [concatRev, this]
  omega

/-- concat(p, reverse(p)) is at least 10p. -/
theorem concatRev_ge (p : ℕ) (hp : 0 < p) : 10 * p ≤ concatRev p := by
  have hL : 1 ≤ (Nat.digits 10 p).length :=
    List.length_pos_iff.2 (Nat.digits_ne_nil_iff_ne_zero.2 (by omega))
  have : 10 ≤ 10 ^ (Nat.digits 10 p).length := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 10) hL
  unfold concatRev
  nlinarith

theorem concatRev_two : concatRev 2 = 22 := by norm_num [concatRev, rev]
theorem concatRev_three : concatRev 3 = 33 := by norm_num [concatRev, rev]

/-- A multiple of 3 above 3 is not prime. -/
theorem not_prime_of_three (n : ℕ) (h3 : n % 3 = 0) (hn : 3 < n) : ¬ n.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

/-- p at hour 2 on the clock of 3: N + 2 lands on hour 0. -/
theorem plus_two_dead (p : ℕ) (hp : 0 < p) (h : p % 3 = 2) : ¬ (concatRev p + 2).Prime := by
  have := concatRev_clock_three p
  have := concatRev_ge p hp
  exact not_prime_of_three _ (by omega) (by omega)

/-- p at hour 1 on the clock of 3: N - 2 lands on hour 0. -/
theorem minus_two_dead (p : ℕ) (hp : 0 < p) (h : p % 3 = 1) : ¬ (concatRev p - 2).Prime := by
  have := concatRev_clock_three p
  have := concatRev_ge p hp
  exact not_prime_of_three _ (by omega) (by omega)

/-- A prime other than 2 and 3 is odd and off hour 0 on the clock of 3. -/
theorem prime_hours (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 2 = 1 ∧ p % 3 ≠ 0 := by
  constructor
  · rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact h0
  · intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- A088883 conjecture: if p is prime and concat(p, reverse(p)) + 2 is prime, then p = 6k + 1. -/
theorem a088883_conjecture (p : ℕ) (hp : p.Prime) (h : (concatRev p + 2).Prime) :
    p % 6 = 1 := by
  by_cases h2 : p = 2
  · subst h2; rw [concatRev_two] at h; norm_num at h
  by_cases h3 : p = 3
  · subst h3; rw [concatRev_three] at h; norm_num at h
  obtain ⟨ho, h0⟩ := prime_hours p hp h2 h3
  have : p % 3 ≠ 2 := fun hh => plus_two_dead p hp.pos hh h
  omega

/-- A088884 conjecture: if p is prime, p ≠ 3, and concat(p, reverse(p)) - 2 is prime,
then p = 6k - 1. -/
theorem a088884_conjecture (p : ℕ) (hp : p.Prime) (h : (concatRev p - 2).Prime) (h3 : p ≠ 3) :
    p % 6 = 5 := by
  by_cases h2 : p = 2
  · subst h2; rw [concatRev_two] at h; norm_num at h
  obtain ⟨ho, h0⟩ := prime_hours p hp h2 h3
  have : p % 3 ≠ 1 := fun hh => minus_two_dead p hp.pos hh h
  omega

/-- The shared observation: concat(p, reverse(p)) + 2 and concat(p, reverse(p)) - 2 are never
both prime. -/
theorem never_both (p : ℕ) (hp : p.Prime) :
    ¬ ((concatRev p + 2).Prime ∧ (concatRev p - 2).Prime) := by
  rintro ⟨hplus, hminus⟩
  by_cases h3 : p = 3
  · subst h3; rw [concatRev_three] at hplus; norm_num at hplus
  have := a088884_conjecture p hp hminus h3
  exact plus_two_dead p hp.pos (by omega) hplus

end A088883
