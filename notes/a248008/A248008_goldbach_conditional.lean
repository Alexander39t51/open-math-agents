import Aliquot

/-!
# A248008: the conditional theorem (Goldbach hypothesis G)

`HypG`: every even `N ≥ 22` is `p + q` with primes `p ≠ q` not dividing `N + 1`.
(Checked by computer for every `N < 10^9`.)

* `odd_of_hypG`: under `HypG` every odd `n` has a witness.
* `two_pow_mul_odd_of_hypG`: under `HypG` every `n = 2^a n'` with `n'` odd and `2^a ∣ σ(n')` has a
  witness.
-/

open ArithmeticFunction

namespace A248008

/-- Every even `N ≥ 22` is a sum of two distinct primes that do not divide `N + 1`. -/
def HypG : Prop :=
  ∀ N : ℕ, 22 ≤ N → Even N →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = N ∧ ¬ p ∣ N + 1 ∧ ¬ q ∣ N + 1

theorem odd_of_hypG (hG : HypG) {n : ℕ} (hn : Odd n) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  by_cases h : 23 ≤ n
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨p, q, hp, hq, hpq, hsum, hpn, hqn⟩ := hG (n - 1) (by omega) ⟨k, by omega⟩
    have e : n - 1 + 1 = n := by omega
    rw [e] at hpn hqn
    exact goldbach_witness_odd hp hq hpq hpn hqn (by omega)
  · have hle : n ≤ 22 := by omega
    interval_cases n
    all_goals first
      | exact absurd hn (by decide)
      | exact ⟨1, by norm_num, by decide +kernel⟩
      | exact ⟨2, by norm_num, by decide +kernel⟩
      | exact ⟨4, by norm_num, by decide +kernel⟩
      | exact ⟨9, by norm_num, by decide +kernel⟩
      | exact ⟨11, by norm_num, by decide +kernel⟩

/-- Small cases of the even theorem: `n' ≤ 21` odd, `a ≥ 1`, `2^a ∣ σ(n')`. -/
theorem two_pow_mul_small {a n' : ℕ} (ha : 1 ≤ a) (hodd : Odd n') (hle : n' ≤ 22)
    (h2 : 2 ^ a ∣ sigma 1 n') :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * n' ∣ sigma 1 (m * (2 ^ a * n')) := by
  have hpos : 0 < sigma 1 n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · subst h0; exact absurd hodd (by decide)
    · exact lt_of_lt_of_le h0 (by
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self n' h0.ne'))
  have hσle : sigma 1 n' ≤ 32 := by
    interval_cases n' <;> first | exact absurd hodd (by decide) | decide +kernel
  have h2a : 2 ^ a ≤ 32 := le_trans (Nat.le_of_dvd hpos h2) hσle
  have ha5 : a ≤ 5 := by
    by_contra hc
    have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases n'
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 1 = 1 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 3 = 4 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨4, by norm_num, by decide +kernel⟩
    · exact ⟨18, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 5 = 6 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨14, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 7 = 8 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨10, by norm_num, by decide +kernel⟩
    · exact ⟨2, by norm_num, by decide +kernel⟩
    · exact ⟨6, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 9 = 13 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 11 = 12 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨5, by norm_num, by decide +kernel⟩
    · exact ⟨10, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 13 = 14 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨4, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 15 = 24 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨18, by norm_num, by decide +kernel⟩
    · exact ⟨52, by norm_num, by decide +kernel⟩
    · exact ⟨16, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 17 = 18 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨14, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 19 = 20 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨12, by norm_num, by decide +kernel⟩
    · exact ⟨8, by norm_num, by decide +kernel⟩
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h2 (by norm_num)
  · exact absurd hodd (by decide)
  · have hσ : sigma 1 21 = 32 := by decide +kernel
    rw [hσ] at h2
    interval_cases a
    · exact ⟨22, by norm_num, by decide +kernel⟩
    · exact ⟨44, by norm_num, by decide +kernel⟩
    · exact ⟨152, by norm_num, by decide +kernel⟩
    · exact ⟨72, by norm_num, by decide +kernel⟩
    · exact ⟨90, by norm_num, by decide +kernel⟩
  · exact absurd hodd (by decide)

theorem two_pow_mul_odd_of_hypG (hG : HypG) {a n' : ℕ} (hodd : Odd n')
    (h2 : 2 ^ a ∣ sigma 1 n') :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * n' ∣ sigma 1 (m * (2 ^ a * n')) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using odd_of_hypG hG hodd
  by_cases h : 23 ≤ n'
  · obtain ⟨k, hk⟩ := hodd
    obtain ⟨p, q, hp, hq, hpq, hsum, hpn, hqn⟩ := hG (n' - 1) (by omega) ⟨k, by omega⟩
    have e : n' - 1 + 1 = n' := by omega
    rw [e] at hpn hqn
    have hn' : n' = p + q + 1 := by omega
    -- p and q are odd
    have hodd2 : ∀ r s : ℕ, r.Prime → s.Prime → r ≠ s → r + s = n' - 1 → r ≠ 2 := by
      intro r s hr hs hrs hsum' h2r
      subst h2r
      rcases Nat.Prime.eq_two_or_odd hs with h | h
      · exact hrs h.symm
      · omega
    have hp2 : p ≠ 2 := hodd2 p q hp hq hpq hsum
    have hq2 : q ≠ 2 := hodd2 q p hq hp (Ne.symm hpq) (by omega)
    have hnd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ n' → ¬ r ∣ 2 ^ a * n' := by
      intro r hr hr2 hrn hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h1 | h1
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h1))
      · exact hrn h1
    subst hn'
    exact goldbach_witness_two_pow hp hq hpq ⟨k, hk⟩ (hnd p hp hp2 hpn) (hnd q hq hq2 hqn) h2
  · exact two_pow_mul_small ha hodd (by omega) h2

end A248008

#print axioms A248008.odd_of_hypG
#print axioms A248008.two_pow_mul_odd_of_hypG
