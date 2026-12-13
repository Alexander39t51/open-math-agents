import PP24
import GoldbachCond

/-!
# A248008: every `n = 2^a p^k`, assuming the Goldbach hypothesis `HypG`

`PPAll` proves every `n = 2^a p^k` (`a ≥ 1`, `p` odd) except when `k` is odd, `p ∣ 2^(2a+1) - 1` and
`2^(a+1) ∣ σ(p^k)`.  In that family `2^a ∣ σ(p^k)`, so the Goldbach witness applies:
`p^k - 1 = q₁ + q₂` gives `m = 2^a q₁ q₂`.  Together with pure prime powers:

* `prime_power_mul_two_pow_of_hypG`: under `HypG`, every `n = 2^a p^k` (`p` prime, any `a`, `k`) has a
  witness.
-/

open ArithmeticFunction

namespace A248008

/-- `n = 2^j`: `m = 2^j - 1` for `j ≥ 1`, `m = 2` for `j = 0`. -/
theorem two_pow_witness (j : ℕ) : ∃ m : ℕ, 0 < m ∧ m + 2 ^ j ∣ sigma 1 (m * 2 ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨2, by norm_num, by decide +kernel⟩
  have h1 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hσ := sigma_prime_pow_pred Nat.prime_two j
  have e1 : (2 : ℕ) - 1 = 1 := rfl
  rw [e1, mul_one] at hσ
  have hodd : ¬ 2 ∣ 2 ^ j - 1 := by
    obtain ⟨c, hc⟩ : 2 ∣ 2 ^ j := dvd_pow_self 2 hj.ne'
    omega
  have hc : Nat.Coprime (2 ^ j - 1) (2 ^ j) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd))
  refine ⟨2 ^ j - 1, by omega, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  have e : 2 ^ j - 1 + 2 ^ j = sigma 1 (2 ^ j) := by
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega
  rw [e]
  exact Dvd.intro_left _ rfl

/-- Under `HypG`, every `n = 2^a p^k` with `p` prime has a witness. -/
theorem prime_power_mul_two_pow_of_hypG (hG : HypG) {a p k : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h := two_pow_witness (a + k)
    rwa [pow_add] at h
  have hodd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using odd_of_hypG hG hodd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := two_pow_witness a
    simpa using h
  by_cases hex : Odd k ∧ p ∣ 2 ^ (2 * a + 1) - 1 ∧ 2 ^ (a + 1) ∣ sigma 1 (p ^ k)
  · exact two_pow_mul_odd_of_hypG hG hodd ((pow_dvd_pow 2 (Nat.le_succ a)).trans hex.2.2)
  · exact PP.two_pow_mul_prime_pow_all ha hp hp2 hk hex

end A248008

#print axioms A248008.prime_power_mul_two_pow_of_hypG
