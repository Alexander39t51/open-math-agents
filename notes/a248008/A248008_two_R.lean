import Boost
import Master

/-!
# A248008 for `n = 2 R` with `gcd(R, σ(R)) = 1`

`R` odd, any number of prime factors.  Three explicit witnesses, none using a Goldbach-type
hypothesis or an auxiliary prime:

* `two_R_mod_one`:  `R ≡ 1 (mod 3)`: `m = 3 σ(R) - 2R` (then `2m ≡ 2 mod 3`, so `3 ∣ σ(2m)`).
* `two_R_mod_two`:  `R ≡ 2 (mod 3)` and `σ(R) = 2u`, `u` odd: `m = 9u - 2R` (`m ≡ 2 mod 3`).
* `two_R_saturated`: `4 ∣ σ(R)` and `7 ∤ R`: `m = 7 σ(R) - 2R`.
-/

open ArithmeticFunction

namespace A248008

lemma self_lt_sigma' {R : ℕ} (hR : 1 < R) : R < sigma 1 R := lt_sigma hR

/-- `R ≡ 1 (mod 3)`, `gcd(R, σ(R)) = 1`: `m = 3 σ(R) - 2R` is a witness for `n = 2R`. -/
theorem two_R_mod_one {R : ℕ} (hR : Odd R) (h3 : R % 3 = 1) (hc : Nat.Coprime R (sigma 1 R))
    (hR1 : 1 < R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * R ∣ sigma 1 (m * (2 * R)) := by
  set S := sigma 1 R with hS
  have hlt : R < S := lt_sigma hR1
  refine ⟨3 * S - 2 * R, by omega, ?_⟩
  have hR3 : Nat.Coprime R 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro h; omega
  have hRm : Nat.Coprime R (3 * S - 2 * R) := by
    have h1 : Nat.Coprime (3 * S) R := (Nat.Coprime.mul_right hR3 hc).symm
    have e : 3 * S - 2 * R + 2 * R = 3 * S := by omega
    have h2 : Nat.Coprime (3 * S - 2 * R) R := by
      rw [← Nat.coprime_add_mul_right_left (3 * S - 2 * R) R 2, e]; exact h1
    exact h2.symm
  have hU : R ∣ (3 * S - 2 * R) * (2 * R) := ⟨(3 * S - 2 * R) * 2, by ring⟩
  have hquot : (3 * S - 2 * R) * (2 * R) / R = 2 * (3 * S - 2 * R) := by
    rw [show (3 * S - 2 * R) * (2 * R) = 2 * (3 * S - 2 * R) * R by ring]
    exact Nat.mul_div_cancel _ (by omega)
  refine a248008_unitary_boost (U := R) (τ := 3) hU ?_ ?_ ?_
  · rw [hquot]
    exact Nat.Coprime.mul_right (Nat.coprime_two_right.2 hR) hRm
  · rw [hquot]
    apply three_dvd_sigma
    omega
  · rw [show 3 * S - 2 * R + 2 * R = 3 * S by omega]

/-- `R ≡ 2 (mod 3)`, `σ(R) = 2u` with `u` odd, `gcd(R, σ(R)) = 1`: `m = 9u - 2R`. -/
theorem two_R_mod_two {R u : ℕ} (hR : Odd R) (h3 : R % 3 = 2) (hu : sigma 1 R = 2 * u)
    (huodd : Odd u) (hc : Nat.Coprime R (sigma 1 R)) (hR1 : 1 < R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * R ∣ sigma 1 (m * (2 * R)) := by
  have hlt : R < sigma 1 R := lt_sigma hR1
  have hRu : Nat.Coprime R u := Nat.Coprime.coprime_dvd_right ⟨2, by rw [hu]; ring⟩ hc
  have hR3 : Nat.Coprime R 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro h; omega
  refine ⟨9 * u - 2 * R, by omega, ?_⟩
  obtain ⟨a, ha⟩ := huodd
  obtain ⟨b, hb⟩ := hR
  have hmodd : Odd (9 * u - 2 * R) := ⟨9 * a + 4 - R, by omega⟩
  have hRm : Nat.Coprime R (9 * u - 2 * R) := by
    have h9 : Nat.Coprime R 9 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact Nat.Coprime.pow_right _ hR3
    have h1 : Nat.Coprime (9 * u) R := (Nat.Coprime.mul_right h9 hRu).symm
    have e : 9 * u - 2 * R + 2 * R = 9 * u := by omega
    have h2 : Nat.Coprime (9 * u - 2 * R) R := by
      rw [← Nat.coprime_add_mul_right_left (9 * u - 2 * R) R 2, e]; exact h1
    exact h2.symm
  have c2R : Nat.Coprime 2 R := Nat.coprime_two_left.2 ⟨b, hb⟩
  have hsU : sigma 1 (2 * R) = 3 * (2 * u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c2R, hu]
    have : sigma 1 2 = 3 := by decide
    rw [this]
  have hU : 2 * R ∣ (9 * u - 2 * R) * (2 * R) := dvd_mul_left _ _
  have hquot : (9 * u - 2 * R) * (2 * R) / (2 * R) = 9 * u - 2 * R :=
    Nat.mul_div_cancel _ (by omega)
  refine a248008_unitary_boost (U := 2 * R) (τ := 3) hU ?_ ?_ ?_
  · rw [hquot]
    exact Nat.Coprime.mul_left (Nat.coprime_two_left.2 hmodd) hRm
  · rw [hquot]
    apply three_dvd_sigma
    omega
  · rw [show 9 * u - 2 * R + 2 * R = 9 * u by omega, hsU]
    exact ⟨2, by ring⟩

/-- `4 ∣ σ(R)`, `gcd(R, 7 σ(R)) = 1`: `m = 7 σ(R) - 2R`. -/
theorem two_R_saturated {R : ℕ} (hR : Odd R) (h4 : 4 ∣ sigma 1 R)
    (hc : Nat.Coprime R (7 * sigma 1 R)) (hR1 : 1 < R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * R ∣ sigma 1 (m * (2 * R)) := by
  have hs4 : sigma 1 (2 ^ 2) = 7 := by decide
  refine saturated_merge (K := 2) (V := R) (by norm_num) (by omega) (by omega)
    (Nat.coprime_two_left.2 hR) ?_ ?_
  · intro r hr hr2
    have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 hr2
    subst this
    rw [hs4]
    obtain ⟨k, hk⟩ := h4
    exact ⟨7 * k, by rw [hk]; ring⟩
  · rw [hs4]; exact hc

end A248008

#print axioms A248008.two_R_mod_one
#print axioms A248008.two_R_mod_two
#print axioms A248008.two_R_saturated
