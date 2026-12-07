module
/-
Solution.lean (UNTRUSTED): the statements of Challenge.lean, verbatim, with proofs.
Counterexample: m = 197 * 7^42, k = 2m + 1 = 122917552020109694292724146797858563307, k % 406 = 337.
The congruence 6^m mod k*m = k*m - 1 is evaluated by the kernel through a binary modular power
(powMod, proved equal to b^e % n). Primality by Mathlib's lucas_primality with witness 6.
No native_decide.
-/
public import Mathlib

@[expose] public section

namespace A337830

/-- A337830: odd k with 6^((k-1)/2) + 1 ≡ 0 (mod k(k-1)/2). -/
def IsA337830 (k : ℕ) : Prop := k % 2 = 1 ∧ (k * (k - 1) / 2) ∣ 6 ^ ((k - 1) / 2) + 1

/-- Binary modular power with explicit fuel (structural recursion, kernel-reducible). -/
def powMod (b n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | f + 1, e => (powMod b n f (e / 2)) ^ 2 * b ^ (e % 2) % n

theorem powMod_eq (b n : ℕ) : ∀ f e, e < 2 ^ f → powMod b n f e = b ^ e % n
  | 0, e, h => by simp at h; subst h; simp [powMod]
  | f + 1, e, h => by
    have ih := powMod_eq b n f (e / 2) (by rw [pow_succ] at h; omega)
    rw [powMod, ih]
    conv_rhs => rw [← Nat.div_add_mod e 2, pow_add, pow_mul]
    rw [← pow_mul, mul_comm 2 (e / 2), pow_mul, Nat.mul_mod, Nat.mul_mod ((b ^ (e / 2)) ^ 2), ← Nat.pow_mod]

/-- 6^m mod k*m = k*m - 1, computed by the kernel through `powMod` (128 squarings). -/
theorem key_powmod :
    6 ^ (197 * 7 ^ 42) % (122917552020109694292724146797858563307 * (197 * 7 ^ 42))
      = 122917552020109694292724146797858563307 * (197 * 7 ^ 42) - 1 := by
  rw [← powMod_eq 6 _ 128 _ (by norm_num)]
  decide +kernel

theorem k_mem : IsA337830 122917552020109694292724146797858563307 := by
  have hm : (122917552020109694292724146797858563307 - 1) / 2 = 197 * 7 ^ 42 := by norm_num
  have hN : 122917552020109694292724146797858563307 * (122917552020109694292724146797858563307 - 1) / 2
      = 122917552020109694292724146797858563307 * (197 * 7 ^ 42) := by norm_num
  refine ⟨by norm_num, ?_⟩
  rw [hm, hN]
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, key_powmod]
  norm_num

theorem wu_A337830_false : ¬ ∀ k, IsA337830 k → 46353707 < k → k % 406 = 1 := by
  intro h
  have := h _ k_mem (by norm_num)
  norm_num at this

/-! ### Optional: the counterexample is prime (Lucas test, witness 6, k - 1 = 2 * 7^42 * 197). -/

theorem zmod_pow (p e : ℕ) (he : e < 2 ^ 128) :
    (6 : ZMod p) ^ e = ((powMod 6 p 128 e : ℕ) : ZMod p) := by
  rw [powMod_eq 6 p 128 e he, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

theorem cast_eq_one_iff (p c : ℕ) : ((c : ℕ) : ZMod p) = 1 ↔ c % p = 1 % p := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

theorem k_prime : Nat.Prime 122917552020109694292724146797858563307 := by
  have hk1 : 122917552020109694292724146797858563307 - 1 = 2 * 7 ^ 42 * 197 := by norm_num
  apply lucas_primality _ (6 : ZMod _)
  · rw [zmod_pow _ _ (by norm_num), cast_eq_one_iff]
    decide +kernel
  · intro q hq hqd
    rw [hk1] at hqd
    have hq' : q = 2 ∨ q = 7 ∨ q = 197 := by
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1
            (hq.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h))
    rw [zmod_pow _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num)), Ne, cast_eq_one_iff]
    rcases hq' with rfl | rfl | rfl <;> decide +kernel

end A337830

