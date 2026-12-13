import ClassMulti

/-!
# A248008: `n = 2^a R` with `R` odd and `gcd(R, σ(R)) = 1`

Let `2^b ∥ σ(R)`.  A witness exists as soon as `R` is coprime to one Mersenne number:

* `b < a`: `gcd(R, 2^(a+b+1) - 1) = 1`, `m = σ(2^(a+b)) σ(R) - n`   (`two_pow_mul_coprime_under`);
* `b = a`: `gcd(R, 2^(2a+2) - 1) = 1`, `m = T' σ(R) - n` with `T' = 2^(2a+2) - 1` or a third
  of it (`two_pow_mul_coprime_crit`);
* `b > a`: `gcd(R, 2^(2a+1) - 1) = 1`, `m = σ(2^(2a)) σ(R) - n`     (`two_pow_mul_coprime_sat`).

The Mersenne numbers appear as `σ(2^j) = 2^(j+1) - 1`.
-/

open ArithmeticFunction

namespace A248008

lemma three_dvd_sigma_two_pow_odd (a : ℕ) : 3 ∣ sigma 1 (2 ^ (a + (a + 1))) := by
  have h := sigma_prime_pow_pred Nat.prime_two (a + (a + 1))
  have e1 : (2 : ℕ) - 1 = 1 := rfl
  rw [e1, mul_one] at h
  have e : 2 ^ (a + (a + 1) + 1) = 4 ^ (a + 1) := by
    rw [show a + (a + 1) + 1 = 2 * (a + 1) by ring, pow_mul]; norm_num
  have h4 : 4 ^ (a + 1) % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [e] at h
  omega

/-- `n = 2^a R`, `2^a ∥ σ(R)` (critical case). -/
theorem two_pow_mul_coprime_crit {a R u : ℕ} (hR : ¬ 2 ∣ R) (hR1 : 1 < R)
    (hc : Nat.Coprime (sigma 1 R) R) (hσ : sigma 1 R = 2 ^ a * u) (hu : u % 2 = 1)
    (hM : Nat.Coprime (sigma 1 (2 ^ (a + (a + 1)))) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  obtain ⟨T2, hT2⟩ := three_dvd_sigma_two_pow_odd a
  have hpred := sigma_prime_pow_pred Nat.prime_two (a + (a + 1))
  have e1 : (2 : ℕ) - 1 = 1 := rfl
  rw [e1, mul_one, hT2] at hpred
  have e : 2 ^ (a + (a + 1) + 1) = 4 * 4 ^ a := by
    rw [show a + (a + 1) + 1 = 2 * (a + 1) by ring, pow_mul, pow_succ]; norm_num; ring
  have h24 : 2 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
  have h2pos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have hT2ge : 2 ^ a ≤ T2 := by rw [e] at hpred; omega
  have hT2pos : 0 < T2 := lt_of_lt_of_le h2pos hT2ge
  have hRσ : R < sigma 1 R := lt_sigma hR1
  have hsz2 : 1 * 2 ^ a * 1 * R < T2 * (2 ^ a * u) := by
    rw [← hσ, one_mul, mul_one]
    calc 2 ^ a * R ≤ T2 * R := Nat.mul_le_mul_right _ hT2ge
      _ < T2 * sigma 1 R := Nat.mul_lt_mul_of_pos_left hRσ hT2pos
  have hsz1 : 1 * 2 ^ a * 1 * R < sigma 1 (2 ^ (a + (a + 1))) * (2 ^ a * u) := by
    refine lt_of_lt_of_le hsz2 (Nat.mul_le_mul_right _ ?_)
    rw [hT2]; omega
  have hD : 2 ^ a * u ∣ sigma 1 (1 ^ 2) * sigma 1 R := by
    rw [← hσ]; simp
  have hsat : ∀ T : ℕ, ∀ p : ℕ, p.Prime → p ∣ 1 → 1 * p ∣ T * (2 ^ a * u) :=
    fun T p hp h => absurd (Nat.dvd_one.1 h) hp.one_lt.ne'
  have hcop1 : Nat.Coprime (sigma 1 (2 ^ (a + (a + 1))) * (2 ^ a * u)) R := by
    rw [← hσ]; exact Nat.Coprime.mul_left hM hc
  have hcop2 : Nat.Coprime (T2 * (2 ^ a * u)) R := by
    rw [← hσ]
    exact Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_left ⟨3, by rw [hT2]; ring⟩ hM) hc
  have h := critical_pair_two_gg (E := 1) (a := a) (K := 1) (V := R) (u1 := u) (u2 := u)
    (g1 := 1) (g2 := 3) (T1 := sigma 1 (2 ^ (a + (a + 1)))) (T2 := T2) Nat.one_pos
    (by norm_num) (by norm_num) hR (Nat.coprime_one_left R) (Nat.coprime_one_left 1)
    (Nat.coprime_one_right R) (one_mul _).symm hT2 hu (by omega) hD (one_dvd _) hD (one_dvd _)
    (hsat _) (hsat _) hcop1 hcop2 hsz1 hsz2
  simpa using h

/-- `n = 2^a R`, `2^b ∥ σ(R)` with `b < a` (under-saturated case). -/
theorem two_pow_mul_coprime_under {a b R u : ℕ} (hR : ¬ 2 ∣ R) (hR1 : 1 < R) (hb : b < a)
    (hc : Nat.Coprime (sigma 1 R) R) (hσ : sigma 1 R = 2 ^ b * u) (hu : u % 2 = 1)
    (hM : Nat.Coprime (sigma 1 (2 ^ (a + b))) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hRσ : R < sigma 1 R := lt_sigma hR1
  have hTge : 2 ^ a ≤ sigma 1 (2 ^ (a + b)) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (self_le_sigma (pow_pos (by norm_num) _))
  have hTpos : 0 < sigma 1 (2 ^ (a + b)) := lt_of_lt_of_le (pow_pos (by norm_num) a) hTge
  have h := under_merge (E := 1) (l := 2) (a := a) (b := b) (K := 1) (V := R)
    (D' := sigma 1 R) Nat.prime_two Nat.one_pos hb (by norm_num) (by norm_num) hR
    (Nat.coprime_one_left R) (Nat.coprime_one_left 1) (Nat.coprime_one_right R)
    (by simp) (one_dvd _) ⟨u, hσ⟩
    (by
      rw [hσ, pow_succ]
      intro h
      have := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num : 0 < 2) b) h
      omega)
    (fun p hp h => absurd (Nat.dvd_one.1 h) hp.one_lt.ne')
    (Nat.Coprime.mul_left hM hc)
    (by
      rw [one_mul, mul_one]
      calc 2 ^ a * R ≤ sigma 1 (2 ^ (a + b)) * R := Nat.mul_le_mul_right _ hTge
        _ < sigma 1 (2 ^ (a + b)) * sigma 1 R := Nat.mul_lt_mul_of_pos_left hRσ hTpos)
  simpa using h

/-- `n = 2^a R`, `2^(a+1) ∣ σ(R)` (saturated case). -/
theorem two_pow_mul_coprime_sat {a R : ℕ} (hR : ¬ 2 ∣ R) (hR1 : 1 < R)
    (hc : Nat.Coprime (sigma 1 R) R) (hσ : 2 ^ (a + 1) ∣ sigma 1 R)
    (hM : Nat.Coprime (sigma 1 (2 ^ (a + a))) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hRσ : R < sigma 1 R := lt_sigma hR1
  have hTge : 2 ^ a ≤ sigma 1 (2 ^ (a + a)) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (self_le_sigma (pow_pos (by norm_num) _))
  have hTpos : 0 < sigma 1 (2 ^ (a + a)) := lt_of_lt_of_le (pow_pos (by norm_num) a) hTge
  have e : 2 ^ a * (2 ^ a * 1) = 2 ^ (a + a) := by rw [mul_one, ← pow_add]
  have h2a : 2 ^ a ∣ sigma 1 R := (pow_dvd_pow 2 (Nat.le_succ a)).trans hσ
  have h := unified_fam (E := 1) (k := 2 ^ a) (t := 1) (V := R) (∅ : Finset ℕ)
    ({()} : Finset Unit) (fun _ => sigma 1 (2 ^ (a + a)) * sigma 1 R)
    (pow_pos (by norm_num) a)
    (by
      have : 0 < 2 ^ a := pow_pos (by norm_num) a
      have : 0 < R := by omega
      positivity)
    (by
      rw [mul_one]
      exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hR))
    (Nat.coprime_one_right _) (Nat.coprime_one_right R) (by simp)
    (by intro i _; rw [e])
    (by intro i _; exact Dvd.dvd.mul_left h2a _)
    (by
      intro i _ p hp hpK
      rw [mul_one] at hpK
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpK)
      subst hp2
      refine Or.inr (Or.inl ⟨by norm_num, ?_⟩)
      rw [← pow_succ]
      exact Dvd.dvd.mul_left hσ _)
    (by intro x hx; simp at hx)
    (by intro i _; exact Nat.Coprime.mul_left hM hc)
    (by
      intro i _
      rw [one_mul, mul_one]
      calc 2 ^ a * R ≤ sigma 1 (2 ^ (a + a)) * R := Nat.mul_le_mul_right _ hTge
        _ < sigma 1 (2 ^ (a + a)) * sigma 1 R := Nat.mul_lt_mul_of_pos_left hRσ hTpos)
  simpa using h

end A248008

#print axioms A248008.two_pow_mul_coprime_crit
#print axioms A248008.two_pow_mul_coprime_under
#print axioms A248008.two_pow_mul_coprime_sat
