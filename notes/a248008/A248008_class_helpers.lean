import ClassMerge

/-! Helper lemmas for the generated case analyses in the class "primes ≡ 2 (mod 3)". -/

open ArithmeticFunction

namespace A248008

lemma sigma_prime' {x : ℕ} (hx : x.Prime) : sigma 1 x = x + 1 := by
  rw [sigma_one_apply, hx.sum_divisors]

lemma cop_of_not_dvd {y A : ℕ} (hy : y.Prime) (h : ¬ y ∣ A) : Nat.Coprime y A :=
  (hy.coprime_iff_not_dvd).2 h

lemma not_dvd_mul_of {y A B : ℕ} (hy : y.Prime) (hA : ¬ y ∣ A) (hB : ¬ y ∣ B) : ¬ y ∣ A * B :=
  fun h => ((hy.dvd_mul).1 h).elim hA hB

lemma prime_ne_dvd {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) : ¬ x ∣ y :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hx hy).1 hd)

lemma six_dvd_succ {y : ℕ} (hy : y.Prime) (hy2 : y ≠ 2) (hy3 : y % 3 = 2) :
    ∃ w, y + 1 = 6 * w := by
  obtain ⟨k, hk⟩ := hy.odd_of_ne_two hy2
  exact ⟨(y + 1) / 6, by omega⟩

lemma coprime_six {x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hx3 : x % 3 = 2) : Nat.Coprime x 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  refine Nat.Coprime.mul_right (cop_of_not_dvd hx ?_) (cop_of_not_dvd hx ?_)
  · exact prime_ne_dvd hx Nat.prime_two hx2
  · intro h
    have := (Nat.prime_dvd_prime_iff_eq hx (by norm_num : Nat.Prime 3)).1 h
    omega

lemma sigma_mul_prime {A y : ℕ} (hy : y.Prime) (hA : ¬ y ∣ A) :
    sigma 1 (A * y) = sigma 1 A * (y + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hy.coprime_iff_not_dvd).2 hA).symm,
    sigma_prime' hy]

lemma class_one {y : ℕ} (hy : y.Prime) (hy3 : y % 3 = 2) :
    ∀ z : ℕ, z.Prime → z ∣ y → z % 3 = 2 := by
  intro z hz hzd
  rw [(Nat.prime_dvd_prime_iff_eq hz hy).1 hzd]; exact hy3

lemma class_mul {A y : ℕ} (hA : ∀ z : ℕ, z.Prime → z ∣ A → z % 3 = 2) (hy : y.Prime)
    (hy3 : y % 3 = 2) : ∀ z : ℕ, z.Prime → z ∣ A * y → z % 3 = 2 := by
  intro z hz hzd
  rcases (hz.dvd_mul).1 hzd with h | h
  · exact hA z hz h
  · rw [(Nat.prime_dvd_prime_iff_eq hz hy).1 h]; exact hy3

end A248008
