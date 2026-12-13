import Mathlib

/-!
# A248008: aliquot and Goldbach witnesses

`s(w) = σ(w) - w` is the aliquot sum.

* `aliquot_witness`: if `n = K · s(w)` with `gcd(w, K n) = 1` and `K ∣ σ(K n)`, then `m = K w` is a
  witness: `m + n = K σ(w)` and `σ(m n) = σ(K n) σ(w)`.
* `goldbach_witness`: the case `w = p q`: if `n = K (p + q + 1)` with primes `p ≠ q` not dividing
  `n` and `K ∣ σ(K n)`, then `m = K p q` is a witness.
* `goldbach_witness_odd`: `K = 1`: if `n = p + q + 1` with primes `p ≠ q` not dividing `n`, then
  `m = p q` is a witness.  So for odd `n` the conjecture follows from a Goldbach statement for
  `n - 1`.
* `goldbach_witness_two_pow`: `K = 2^a`: `n = 2^a n'`, `n' = p + q + 1` odd, `2^a ∣ σ(n')`.
* `prime_sq_witness`: `w = p^2`: `n = K (p + 1)`.
-/

open ArithmeticFunction

namespace A248008

theorem aliquot_witness {n K w : ℕ} (hK : 0 < K) (hw : 0 < w)
    (hcop : Nat.Coprime w (K * n)) (hs : n + K * w = K * sigma 1 w)
    (hKs : K ∣ sigma 1 (K * n)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨K * w, Nat.mul_pos hK hw, ?_⟩
  have e : K * w * n = w * (K * n) := by ring
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hcop, add_comm, hs, mul_comm (sigma 1 w)]
  exact Nat.mul_dvd_mul hKs (dvd_refl _)

lemma sigma_one_prime {q : ℕ} (hq : q.Prime) : sigma 1 q = q + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hq
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]; omega

theorem goldbach_witness {n K p q : ℕ} (hK : 0 < K) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : ¬ p ∣ n) (hqn : ¬ q ∣ n) (hn : n = K * (p + q + 1))
    (hKs : K ∣ sigma 1 (K * n)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  have hKn : K ∣ n := ⟨_, hn⟩
  have hcp : ∀ r : ℕ, r.Prime → ¬ r ∣ n → Nat.Coprime r (K * n) := by
    intro r hr hrn
    refine (Nat.Prime.coprime_iff_not_dvd hr).2 (fun h => ?_)
    rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
    · exact hrn (h1.trans hKn)
    · exact hrn h1
  have hσ : sigma 1 (p * q) = (p + 1) * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).2 hpq),
      sigma_one_prime hp, sigma_one_prime hq]
  refine aliquot_witness (w := p * q) hK (Nat.mul_pos hp.pos hq.pos)
    (Nat.Coprime.mul_left (hcp p hp hpn) (hcp q hq hqn)) ?_ hKs
  rw [hσ, hn]; ring

/-- Odd `n`: a Goldbach representation `n - 1 = p + q` with `p ≠ q` not dividing `n` gives the
witness `m = p q`. -/
theorem goldbach_witness_odd {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : ¬ p ∣ n) (hqn : ¬ q ∣ n) (hn : n = p + q + 1) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) :=
  goldbach_witness (K := 1) Nat.one_pos hp hq hpq hpn hqn (by rw [hn, one_mul]) (one_dvd _)

/-- `n = 2^a n'` with `n' = p + q + 1` odd and `2^a ∣ σ(n')`: the witness is `m = 2^a p q`. -/
theorem goldbach_witness_two_pow {a p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hodd : Odd (p + q + 1))
    (hpn : ¬ p ∣ 2 ^ a * (p + q + 1)) (hqn : ¬ q ∣ 2 ^ a * (p + q + 1))
    (h2 : 2 ^ a ∣ sigma 1 (p + q + 1)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * (p + q + 1) ∣ sigma 1 (m * (2 ^ a * (p + q + 1))) := by
  refine goldbach_witness (K := 2 ^ a) (pow_pos (by norm_num) a) hp hq hpq hpn hqn rfl ?_
  have e : 2 ^ a * (2 ^ a * (p + q + 1)) = 2 ^ (2 * a) * (p + q + 1) := by ring
  have hc : Nat.Coprime (2 ^ (2 * a)) (p + q + 1) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (fun h => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)))
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc]
  exact Dvd.dvd.mul_left h2 _

/-- `w = p^2`: `n = K (p + 1)`, `p ∤ n`, `K ∣ σ(K n)`: the witness is `m = K p^2`. -/
theorem prime_sq_witness {n K p : ℕ} (hK : 0 < K) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hn : n = K * (p + 1)) (hKs : K ∣ sigma 1 (K * n)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  have hKn : K ∣ n := ⟨_, hn⟩
  have hcp : Nat.Coprime p (K * n) := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => ?_)
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact hpn (h1.trans hKn)
    · exact hpn h1
  have hσ : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]; ring
  refine aliquot_witness (w := p ^ 2) hK (pow_pos hp.pos 2) (Nat.Coprime.pow_left 2 hcp) ?_ hKs
  rw [hσ, hn]; ring

end A248008

#print axioms A248008.aliquot_witness
#print axioms A248008.goldbach_witness
#print axioms A248008.goldbach_witness_odd
#print axioms A248008.goldbach_witness_two_pow
#print axioms A248008.prime_sq_witness
