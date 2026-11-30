import A248Old
import Master
import Merge

/-!
# A248008 for every `n = 2 p q`

`two_mul_prime_mul_prime`: for distinct odd primes `p, q`, `n = 2 p q` has a witness.

* `3 ∈ {p, q}`: the family `6 q`; `7 ∈ {p, q}`: the family `14 q` (earlier results).
* a collision `p ∣ q + 1` (or `q ∣ p + 1`): `merge_pair` with the free cofactor `E = 2`:
  `m = (p² + p + 1)(q + 1)/2^i - n`, `i ∈ {0, 1}`.
* no collision and `7 ∤ n`: `saturated_merge` with `K = 2`: `m = 7 (p + 1)(q + 1) - n`.
-/

open ArithmeticFunction

namespace A248008

lemma not_self_dvd_succ {y : ℕ} (hy : 2 ≤ y) : ¬ y ∣ y + 1 := fun h => by
  have := (Nat.dvd_add_right (dvd_refl y)).1 h
  have := Nat.le_of_dvd one_pos this
  omega

/-- No collision and `7 ∤ p q`: `m = 7 (p + 1)(q + 1) - 2 p q`. -/
theorem two_pq_saturated {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (h1 : ¬ p ∣ q + 1) (h2 : ¬ q ∣ p + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * (p * q) ∣ sigma 1 (m * (2 * (p * q))) := by
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hs : sigma 1 (p * q) = (p + 1) * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cpq, sigma_one_apply, sigma_one_apply,
      hp.sum_divisors, hq.sum_divisors]
  have hs4 : sigma 1 (2 ^ 2) = 7 := by decide
  have hpodd := hp.odd_of_ne_two hp2
  have hqodd := hq.odd_of_ne_two hq2
  have p7 : Nat.Prime 7 := by norm_num
  have cp : ∀ {u : ℕ}, ¬ p ∣ u → Nat.Coprime p u := fun h => (hp.coprime_iff_not_dvd).2 h
  have cq : ∀ {u : ℕ}, ¬ q ∣ u → Nat.Coprime q u := fun h => (hq.coprime_iff_not_dvd).2 h
  have hp7' : ¬ p ∣ 7 := fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp p7).1 h)
  have hq7' : ¬ q ∣ 7 := fun h => hq7 ((Nat.prime_dvd_prime_iff_eq hq p7).1 h)
  refine saturated_merge (K := 2) (V := p * q) (by norm_num) (Nat.mul_pos hp.pos hq.pos)
    (by have := hp.two_le; have := hq.two_le; nlinarith) ?_ ?_ ?_
  · exact Nat.Coprime.mul_right (Nat.coprime_two_left.2 hpodd) (Nat.coprime_two_left.2 hqodd)
  · intro r hr hr2
    have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 hr2
    subst this
    rw [hs4, hs]
    obtain ⟨a, ha⟩ := hpodd
    obtain ⟨b, hb⟩ := hqodd
    exact ⟨7 * ((a + 1) * (b + 1)), by rw [ha, hb]; ring⟩
  · rw [hs4, hs]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact Nat.Coprime.mul_right (cp hp7') (Nat.Coprime.mul_right
        (cp (not_self_dvd_succ hp.two_le)) (cp h1))
    · exact Nat.Coprime.mul_right (cq hq7') (Nat.Coprime.mul_right (cq h2)
        (cq (not_self_dvd_succ hq.two_le)))

/-- **Every `n = 2 p q`** with `p ≠ q` odd primes has a witness. -/
theorem two_mul_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * (p * q) ∣ sigma 1 (m * (2 * (p * q))) := by
  have key : ∀ {x y : ℕ}, x.Prime → y.Prime → x ≠ 2 → y ≠ 2 → x ≠ y →
      (x = 3 ∨ x = 7 ∨ x ∣ y + 1) →
      ∃ m : ℕ, 0 < m ∧ m + 2 * (x * y) ∣ sigma 1 (m * (2 * (x * y))) := by
    intro x y hx hy hx2 hy2 hxy h
    rcases h with rfl | rfl | hcol
    · have := a248008_six_mul_prime hy
      rw [show 2 * (3 * y) = 6 * y by ring]; exact this
    · have := fourteen_q hy
      rw [show 2 * (7 * y) = 14 * y by ring]; exact this
    · by_cases hx3 : x = 3
      · subst hx3
        have := a248008_six_mul_prime hy
        rw [show 2 * (3 * y) = 6 * y by ring]; exact this
      · have hx5 : 4 ≤ x := by
          have := hx.two_le
          rcases Nat.lt_or_ge x 4 with h | h
          · interval_cases x
            · exact absurd rfl hx2
            · exact absurd rfl hx3
          · exact h
        have hyE : ¬ y ∣ 2 := fun h =>
          hy2 ((Nat.prime_dvd_prime_iff_eq hy Nat.prime_two).1 h)
        have := merge_pair (E := 2) hx hy hx2 hy2 (by norm_num) hcol (by omega) hyE
        rw [show 2 * (x * y) = 2 * x * y by ring]; exact this
  by_cases hA : p = 3 ∨ p = 7 ∨ p ∣ q + 1
  · exact key hp hq hp2 hq2 hpq hA
  · by_cases hB : q = 3 ∨ q = 7 ∨ q ∣ p + 1
    · have := key hq hp hq2 hp2 (Ne.symm hpq) hB
      rw [show p * q = q * p by ring]; exact this
    · push_neg at hA hB
      exact two_pq_saturated hp hq hp2 hq2 hpq hA.2.1 hB.2.1 hA.2.2 hB.2.2

end A248008

#print axioms A248008.two_mul_prime_mul_prime
