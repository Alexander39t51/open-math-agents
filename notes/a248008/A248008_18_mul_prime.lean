import ClassBoost

/-!
# A248008: every `n = 18 p`, `p > 5` prime

A worked family for the master theorems of `ClassMulti` / `ClassBoost`.

* `p ≡ 1 (mod 3)`: residue boost.  `m = 6 (p + 4)`, `m + n = 24 (p + 1)`; `p + 4 ≡ 2 (mod 3)`
  gives `3 ∣ σ(p + 4)`  (`unified_famb`, `k = 6`, `t = 3`, `τ = 3`).
* `p ≡ 2 (mod 3)`, `3 ∥ p + 1`: `m + n = 280 (p + 1)` (3 is low, 2 saturated).
* `9 ∥ p + 1`: `m + n = 280 (p + 1) / 3`.
* `27 ∣ p + 1`, `p ≡ 3 (mod 4)`: `m + n = 847 (p + 1)` (2 and 9 saturated).
* `27 ∣ p + 1`, `p ≡ 1 (mod 4)`: 2 is critical; `m + n = 15 · 121 (p + 1)` or
  `5 · 121 (p + 1)` (`critical_pair_two_gg`).

The cases `n = 36, 54, 90` (`p = 2, 3, 5`) are not included.
-/

set_option linter.unusedTactic false

open ArithmeticFunction

namespace A248008

lemma s_2_2 : sigma 1 (2 ^ 2) = 7 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]; norm_num [Finset.sum_range_succ]
lemma s_2_3 : sigma 1 (2 ^ 3) = 15 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]; norm_num [Finset.sum_range_succ]
lemma s_3_3 : sigma 1 (3 ^ 3) = 40 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]; norm_num [Finset.sum_range_succ]
lemma s_3_4 : sigma 1 (3 ^ 4) = 121 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]; norm_num [Finset.sum_range_succ]
lemma s108 : sigma 1 (6 * (6 * 3)) = 280 := by
  have e : 6 * (6 * 3) = 2 ^ 2 * 3 ^ 3 := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime (by norm_num), s_2_2, s_3_3]
  norm_num
lemma s324 : sigma 1 (18 * (18 * 1)) = 847 := by
  have e : 18 * (18 * 1) = 2 ^ 2 * 3 ^ 4 := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime (by norm_num), s_2_2, s_3_4]
  norm_num
lemma s81 : sigma 1 (9 ^ 2) = 121 := by
  have e : 9 ^ 2 = 3 ^ 4 := by norm_num
  rw [e, s_3_4]

lemma prime_dvd_18 {q : ℕ} (hq : q.Prime) (h : q ∣ 18) : q = 2 ∨ q = 3 := by
  have h' : q ∣ 2 * 3 ^ 2 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hq).1 h' with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h3))

set_option maxHeartbeats 2000000 in
/-- **Every `n = 18 p`** with `p > 5` prime has a witness. -/
theorem a248008_18_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    ∃ m : ℕ, 0 < m ∧ m + 18 * p ∣ sigma 1 (m * (18 * p)) := by
  have hsp : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have c2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes Nat.prime_five hp).2 (by omega)
  have cc : ∀ c, c ∣ 2 ^ 6 * 3 ^ 6 * 5 ^ 3 * 7 ^ 3 * 11 ^ 3 → p ≠ 7 → p ≠ 11 →
      Nat.Coprime c p := by
    intro c hc h7 h11
    have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by norm_num) hp).2 (Ne.symm h7)
    have c11 : Nat.Coprime 11 p := (Nat.coprime_primes (by norm_num) hp).2 (Ne.symm h11)
    exact Nat.Coprime.coprime_dvd_left hc
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 6 c2) (Nat.Coprime.pow_left 6 c3)) (Nat.Coprime.pow_left 3 c5))
        (Nat.Coprime.pow_left 3 c7)) (Nat.Coprime.pow_left 3 c11))
  have c7' : ∀ c, c ∣ 2 ^ 6 * 3 ^ 6 * 5 ^ 3 * 7 ^ 3 → p ≠ 7 → Nat.Coprime c p := by
    intro c hc h7
    have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by norm_num) hp).2 (Ne.symm h7)
    exact Nat.Coprime.coprime_dvd_left hc
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 6 c2) (Nat.Coprime.pow_left 6 c3)) (Nat.Coprime.pow_left 3 c5))
        (Nat.Coprime.pow_left 3 c7))
  have c0 : ∀ c, c ∣ 2 ^ 6 * 3 ^ 6 * 5 ^ 3 → Nat.Coprime c p := by
    intro c hc
    exact Nat.Coprime.coprime_dvd_left hc
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 6 c2) (Nat.Coprime.pow_left 6 c3)) (Nat.Coprime.pow_left 3 c5))
  have cpp : Nat.Coprime (p + 1) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl p)).1 h))))
  have cdiv : ∀ d, d ∣ p + 1 → Nat.Coprime d p := fun d hd => Nat.Coprime.coprime_dvd_left hd cpp
  have hn3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h; omega
  have hn2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
  have hppos := hp.pos
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h3 | h3
  · -- boost
    have h := unified_famb (E := 1) (k := 6) (t := 3) (V := p) (∅ : Finset ℕ)
      ({()} : Finset Unit) (fun _ => 24 * (p + 1)) (fun _ => 3) (by norm_num) (by omega)
      (c0 _ (by norm_num)) (Nat.coprime_one_right _) (Nat.coprime_one_right p) (by simp)
      (by intro i _; beta_reduce; rw [s108, hsp]; exact ⟨35, by ring⟩)
      (by intro i _; exact ⟨4 * (p + 1), by ring⟩)
      (by
        intro i _ w hw
        beta_reduce at hw
        rw [one_mul]
        exact three_dvd_sigma (by omega))
      (by
        intro i _ q hq hqK
        beta_reduce
        rcases prime_dvd_18 hq (by norm_num at hqK; exact hqK) with rfl | rfl
        · exact Or.inr (Or.inl ⟨by norm_num, ⟨2 * (p + 1), by ring⟩⟩)
        · refine Or.inl ⟨dvd_refl 3, fun h => ?_⟩
          have h' : 18 ∣ 24 * (p + 1) := by simpa using h
          omega)
      (by intro x hx; simp at hx)
      (by intro i _; exact Nat.Coprime.mul_left (c0 _ (by norm_num)) cpp)
      (by intro i _; beta_reduce; omega)
    simpa using h
  · obtain ⟨q1, hq1⟩ : 3 ∣ p + 1 := by omega
    have hp7 : p ≠ 7 := by omega
    by_cases h9 : 3 ∣ q1
    · obtain ⟨q2, hq2⟩ := h9
      by_cases h27 : 3 ∣ q2
      · obtain ⟨q3, hq3⟩ := h27
        have hp11 : p ≠ 11 := by omega
        have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h4 with h4 | h4
        · -- 2 is critical
          obtain ⟨j2, hj2⟩ : 54 ∣ p + 1 := by omega
          have hj2o : j2 % 2 = 1 := by omega
          have hD : 2 ^ 1 * (121 * (27 * j2)) ∣ sigma 1 (9 ^ 2) * sigma 1 p := by
            rw [s81, hsp, hj2]; exact ⟨1, by ring⟩
          have hsat : ∀ T : ℕ, ∀ q : ℕ, q.Prime → q ∣ 9 → 9 * q ∣ T * (2 ^ 1 * (121 * (27 * j2))) := by
            intro T q hq hq9
            have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1
              (hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 by norm_num; exact hq9))
            subst hq3'
            exact ⟨T * 2 * 121 * j2, by ring⟩
          have hcop : ∀ T : ℕ, T ∣ 15 → Nat.Coprime (T * (2 ^ 1 * (121 * (27 * j2)))) p := by
            intro T hT
            exact Nat.Coprime.mul_left (c0 _ (hT.trans (by norm_num)))
              (Nat.Coprime.mul_left (c0 _ (by norm_num))
                (Nat.Coprime.mul_left (cc _ (by norm_num) hp7 hp11)
                  (Nat.Coprime.mul_left (c0 _ (by norm_num)) (cdiv _ ⟨54, by rw [hj2]; ring⟩))))
          have hu1 : (121 * (27 * j2)) % 2 = 1 := by
            have e : 121 * (27 * j2) = 3267 * j2 := by ring
            rw [e]; omega
          have hpair : (121 * (27 * j2) + 1 + 121 * (27 * j2) + 3) % 4 = 2 := by
            have e : 121 * (27 * j2) + 1 + 121 * (27 * j2) + 3 = 6534 * j2 + 4 := by ring
            rw [e]; omega
          have hg1 : sigma 1 (2 ^ (1 + (1 + 1))) = 1 * 15 := by rw [one_mul]; exact s_2_3
          have hg2 : sigma 1 (2 ^ (1 + (1 + 1))) = 3 * 5 := s_2_3
          have hs2 : 1 * 2 ^ 1 * 9 * p < 5 * (2 ^ 1 * (121 * (27 * j2))) := by
            have e1 : 1 * 2 ^ 1 * 9 * p = 18 * p := by ring
            have e2 : 5 * (2 ^ 1 * (121 * (27 * j2))) = 32670 * j2 := by ring
            rw [e1, e2]; linarith
          have hs1 : 1 * 2 ^ 1 * 9 * p < 15 * (2 ^ 1 * (121 * (27 * j2))) := by
            have e1 : 1 * 2 ^ 1 * 9 * p = 18 * p := by ring
            have e2 : 15 * (2 ^ 1 * (121 * (27 * j2))) = 98010 * j2 := by ring
            rw [e1, e2]; linarith
          have h := critical_pair_two_gg (E := 1) (a := 1) (K := 9) (V := p)
            (u1 := 121 * (27 * j2)) (u2 := 121 * (27 * j2)) (g1 := 1) (g2 := 3) (T1 := 15)
            (T2 := 5) (by norm_num) (by norm_num) (by norm_num) hn2 (c0 _ (by norm_num))
            (Nat.coprime_one_right _) (Nat.coprime_one_right p)
            hg1 hg2
            hu1 hpair hD ⟨2 * 121 * 3 * j2, by ring⟩ hD ⟨2 * 121 * 3 * j2, by ring⟩
            (hsat 15) (hsat 5) (hcop 15 (dvd_refl _)) (hcop 5 (by norm_num))
            hs1 hs2
          have e18 : 1 * 2 ^ 1 * 9 * p = 18 * p := by ring
          rw [e18] at h
          exact h
        · -- 2 and 9 saturated
          obtain ⟨j, hj⟩ : 108 ∣ p + 1 := by omega
          have h := unified_fam (E := 1) (k := 18) (t := 1) (V := p) (∅ : Finset ℕ)
            ({()} : Finset Unit) (fun _ => 847 * (p + 1)) (by norm_num) (by omega)
            (c0 _ (by norm_num)) (Nat.coprime_one_right _) (Nat.coprime_one_right p) (by simp)
            (by intro i _; beta_reduce; rw [s324, hsp])
            (by intro i _; exact ⟨847 * 6 * j, by rw [hj]; ring⟩)
            (by
              intro i _ q hq hqK
              beta_reduce
              rcases prime_dvd_18 hq (by norm_num at hqK; exact hqK) with rfl | rfl
              · exact Or.inr (Or.inl ⟨by norm_num, ⟨847 * 3 * j, by rw [hj]; ring⟩⟩)
              · exact Or.inr (Or.inl ⟨by norm_num, ⟨847 * 2 * j, by rw [hj]; ring⟩⟩))
            (by intro x hx; simp at hx)
            (by intro i _; exact Nat.Coprime.mul_left (cc _ (by norm_num) hp7 hp11) cpp)
            (by intro i _; beta_reduce; omega)
          simpa using h
      · -- 9 ∥ p + 1
        have h := unified_fam (E := 1) (k := 6) (t := 3) (V := p) (∅ : Finset ℕ)
          ({()} : Finset Unit) (fun _ => 840 * q2) (by norm_num) (by omega)
          (c0 _ (by norm_num)) (Nat.coprime_one_right _) (Nat.coprime_one_right p) (by simp)
          (by
            intro i _; beta_reduce; rw [s108, hsp, hq1, hq2]; exact ⟨3, by ring⟩)
          (by intro i _; exact ⟨140 * q2, by ring⟩)
          (by
            intro i _ q hq hqK
            beta_reduce
            rcases prime_dvd_18 hq (by norm_num at hqK; exact hqK) with rfl | rfl
            · exact Or.inr (Or.inl ⟨by norm_num, ⟨70 * q2, by ring⟩⟩)
            · refine Or.inl ⟨dvd_refl 3, fun h => ?_⟩
              have h' : 18 ∣ 840 * q2 := by simpa using h
              omega)
          (by intro x hx; simp at hx)
          (by
            intro i _
            exact Nat.Coprime.mul_left (c7' _ (by norm_num) hp7)
              (cdiv _ ⟨9, by rw [hq1, hq2]; ring⟩))
          (by intro i _; beta_reduce; omega)
        simpa using h
    · -- 3 ∥ p + 1
      have h := unified_fam (E := 1) (k := 6) (t := 3) (V := p) (∅ : Finset ℕ)
        ({()} : Finset Unit) (fun _ => 280 * (p + 1)) (by norm_num) (by omega)
        (c0 _ (by norm_num)) (Nat.coprime_one_right _) (Nat.coprime_one_right p) (by simp)
        (by intro i _; beta_reduce; rw [s108, hsp])
        (by intro i _; exact ⟨140 * q1, by rw [hq1]; ring⟩)
        (by
          intro i _ q hq hqK
          beta_reduce
          rcases prime_dvd_18 hq (by norm_num at hqK; exact hqK) with rfl | rfl
          · exact Or.inr (Or.inl ⟨by norm_num, ⟨70 * q1, by rw [hq1]; ring⟩⟩)
          · refine Or.inl ⟨dvd_refl 3, fun h => ?_⟩
            have h' : 18 ∣ 280 * (p + 1) := by simpa using h
            omega)
        (by intro x hx; simp at hx)
        (by intro i _; exact Nat.Coprime.mul_left (c7' _ (by norm_num) hp7) cpp)
        (by intro i _; beta_reduce; omega)
      simpa using h

end A248008

#print axioms A248008.a248008_18_mul_prime
