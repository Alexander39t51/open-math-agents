import A248TwoAP
import PPOdd

/-!
# A248008 for `n = 2^a p^k`: summary statements

* `two_pow_mul_prime_even_pow_all`: every `n = 2^a p^(2j)` (`p` an odd prime, `a, j ≥ 1`).
* `two_pow_mul_prime_pow_all`: every `n = 2^a p^k` (`a, k ≥ 1`), unless `k` is odd,
  `p ∣ 2^(2a+1) - 1` and `2^(a+1) ∣ σ(p^k)`.
-/

open ArithmeticFunction

namespace A248008.PP

/-- **Every `n = 2^a p^(2j)`** has a witness. -/
theorem two_pow_mul_prime_even_pow_all {a p j : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * j) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * j))) := by
  by_cases hex : a = 1 ∧ p = 3
  · obtain ⟨rfl, rfl⟩ := hex
    rcases Nat.even_or_odd j with ⟨h, rfl⟩ | ⟨i, rfl⟩
    · have e : h + h = 2 * h := by ring
      rw [e]
      exact A248008.two_pow_mul_prime_pow_four le_rfl (by omega) Nat.prime_three (by norm_num)
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have := A248008.two_pow_mul_prime_sq (a := 1) (p := 3) le_rfl Nat.prime_three
          (by norm_num) (by intro h; norm_num at h)
        have e : 2 * (2 * 0 + 1) = 2 := by norm_num
        rw [e]
        exact this
      · exact even_pow_G3 hi
  · exact two_pow_mul_prime_even_pow ha hp hp2 hj hex

/-- **Every `n = 2^a p^k`** has a witness, unless `k` is odd, `p ∣ 2^(2a+1) - 1` and
`2^(a+1) ∣ σ(p^k)`. -/
theorem two_pow_mul_prime_pow_all {a p k : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k)
    (hex : ¬ (Odd k ∧ p ∣ 2 ^ (2 * a + 1) - 1 ∧ 2 ^ (a + 1) ∣ sigma 1 (p ^ k))) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk'
  · have e : j + j = 2 * j := by ring
    rw [e]
    exact two_pow_mul_prime_even_pow_all ha hp hp2 (by omega)
  · exact two_pow_mul_prime_odd_pow ha hp hp2 hk' (fun h => hex ⟨hk', h⟩)

end A248008.PP

#print axioms A248008.PP.two_pow_mul_prime_even_pow_all
#print axioms A248008.PP.two_pow_mul_prime_pow_all
