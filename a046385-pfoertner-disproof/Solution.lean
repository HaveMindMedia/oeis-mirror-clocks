module
/-
Solution.lean (UNTRUSTED): the statements of Challenge.lean, verbatim, with proofs.
Witnesses (found by a palindrome search that builds each palindrome by mirroring its half):
  2703804314134083072 = 2^9 * 3 * 11^2 * 1884881 * 7718177           (14 prime factors)
  4648913231323198464 = 2^10 * 3^4 * 11 * 757 * 919 * 7324237        (18 prime factors)
The factor list is matched to Nat.primeFactorsList by Mathlib's uniqueness lemma
(Nat.primeFactorsList_unique, a permutation), primality by norm_num, digits by norm_num.
No native_decide.
-/
public import Mathlib

@[expose] public section

namespace A046385

/-- n is a palindrome in base 10. -/
def IsPal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- P is a palindrome with exactly n prime factors counted with multiplicity, all palindromes. -/
def IsPalPrimeProduct (n P : ℕ) : Prop :=
  IsPal P ∧ P.primeFactorsList.length = n ∧ ∀ p ∈ P.primeFactorsList, IsPal p

/-- A list of palindromic primes whose product is a palindrome P gives IsPalPrimeProduct. -/
theorem of_list (P : ℕ) (l : List ℕ) (hprod : l.prod = P) (hl : ∀ p ∈ l, p.Prime ∧ IsPal p)
    (hP : IsPal P) : IsPalPrimeProduct l.length P := by
  have hperm := Nat.primeFactorsList_unique hprod (fun p hp => (hl p hp).1)
  exact ⟨hP, hperm.length_eq.symm, fun p hp => (hl p (hperm.mem_iff.2 hp)).2⟩

theorem a046385_fourteen : IsPalPrimeProduct 14 2703804314134083072 :=
  of_list _ [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 11, 1884881, 7718177] (by norm_num)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]; norm_num [IsPal])
    (by norm_num [IsPal])

/-- Pfoertner's conjecture on A046385 is false: there is a palindrome with exactly 14
palindromic prime factors (with multiplicity) and no other prime factors. -/
theorem pfoertner_A046385_false :
    ¬ ∀ n P, IsPalPrimeProduct n P → n ≤ 13 ∨ n = 15 ∨ n = 16 ∨ n = 20 := by
  intro h
  have := h 14 _ a046385_fourteen
  omega

/-- 4648913231323198464 is a palindrome with exactly 18 palindromic prime factors. -/
theorem a046385_eighteen : IsPalPrimeProduct 18 4648913231323198464 :=
  of_list _ [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 757, 919, 7324237] (by norm_num)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]; norm_num [IsPal])
    (by norm_num [IsPal])

end A046385
