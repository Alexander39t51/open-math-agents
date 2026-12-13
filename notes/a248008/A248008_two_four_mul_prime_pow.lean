import ClassBoost
import PPAll

/-!
# A248008: every `n = 2 p^k` and every `n = 4 p^k`

`PPAll` leaves out `n = 2^a p^k` with `k` odd, `p ∣ 2^(2a+1) - 1`, `2^(a+1) ∣ σ(p^k)`.
For `a = 1` this is `n = 2 · 7^k`, for `a = 2` it is `n = 4 · 31^k` (`k` odd).  Both are closed
by the residue boost (`unified_famb`):

* `n = 2 · 7^k`:  `m = 3 σ(7^k) - n`,  `w = m / 2 ≡ 2 (mod 3)`;
* `n = 4 · 31^k`: `m = 6 σ(31^k) - n`, `w = m / 4 ≡ 5 (mod 6)`.
-/

open ArithmeticFunction

namespace A248008.PP

lemma coprime_sigma_pow_self {p k : ℕ} (hp : p.Prime) : Nat.Coprime (sigma 1 (p ^ k)) (p ^ k) := by
  refine Nat.Coprime.pow_right k ?_
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; exact hp.one_lt.ne'
  · intro h
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero] at h
    have h2 : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
      Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h))

/-- `n = 2 · 7^k`, `k` odd. -/
theorem two_mul_seven_pow_odd {t : ℕ} :
    ∃ m : ℕ, 0 < m ∧ m + 2 * 7 ^ (2 * t + 1) ∣ sigma 1 (m * (2 * 7 ^ (2 * t + 1))) := by
  have h7 : Nat.Prime 7 := by norm_num
  set P := 7 ^ (2 * t + 1) with hP
  obtain ⟨s, hs⟩ : (7 + 1) ∣ sigma 1 P := A248008.succ_dvd_sigma_odd_pow h7
  have hPpos : 0 < P := pow_pos (by norm_num) _
  have hle : P ≤ sigma 1 P := self_le_sigma hPpos
  have hmod : P % 3 = 1 := by rw [hP, Nat.pow_mod]; norm_num
  have hc : Nat.Coprime (sigma 1 P) P := coprime_sigma_pow_self h7
  have c3 : Nat.Coprime 3 P := Nat.Coprime.pow_right _ (by norm_num)
  have s4 : sigma 1 (2 * (2 * 1)) = 7 := by
    have e : 2 * (2 * 1) = 2 ^ 2 := by norm_num
    rw [e, sigma_one_apply_prime_pow Nat.prime_two]; norm_num [Finset.sum_range_succ]
  have h := unified_famb (E := 1) (k := 2) (t := 1) (V := P) (∅ : Finset ℕ)
    ({()} : Finset Unit) (fun _ => 3 * sigma 1 P) (fun _ => 3) (by norm_num) (by positivity)
    (Nat.Coprime.pow_right _ (by norm_num)) (Nat.coprime_one_right _) (Nat.coprime_one_right P)
    (by simp)
    (by intro i _; rw [s4]; exact ⟨7, by ring⟩)
    (by intro i _; exact ⟨3 * (4 * s), by rw [hs]; ring⟩)
    (by
      intro i _ w hw
      rw [one_mul]
      refine three_dvd_sigma ?_
      have hw' : 3 * sigma 1 P - 1 * (2 * 1) * P = 2 * w := hw
      omega)
    (by
      intro i _ q hq hqK
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (by simpa using hqK)
      subst hq2
      exact Or.inr (Or.inl ⟨by norm_num, ⟨3 * (2 * s), by rw [hs]; ring⟩⟩))
    (by intro x hx; simp at hx)
    (by intro i _; exact Nat.Coprime.mul_left c3 hc)
    (by intro i _; show 1 * (2 * 1) * P < 3 * sigma 1 P; omega)
  simpa using h

/-- `n = 4 · 31^k`, `k` odd. -/
theorem four_mul_31_pow_odd {t : ℕ} :
    ∃ m : ℕ, 0 < m ∧ m + 4 * 31 ^ (2 * t + 1) ∣ sigma 1 (m * (4 * 31 ^ (2 * t + 1))) := by
  have h31 : Nat.Prime 31 := by norm_num
  set P := 31 ^ (2 * t + 1) with hP
  obtain ⟨s, hs⟩ : (31 + 1) ∣ sigma 1 P := A248008.succ_dvd_sigma_odd_pow h31
  have hPpos : 0 < P := pow_pos (by norm_num) _
  have hle : P ≤ sigma 1 P := self_le_sigma hPpos
  have hmod : P % 6 = 1 := by rw [hP, Nat.pow_mod]; norm_num
  have hc : Nat.Coprime (sigma 1 P) P := coprime_sigma_pow_self h31
  have c6 : Nat.Coprime 6 P := Nat.Coprime.pow_right _ (by norm_num)
  have s16 : sigma 1 (4 * (4 * 1)) = 31 := by
    have e : 4 * (4 * 1) = 2 ^ 4 := by norm_num
    rw [e, sigma_one_apply_prime_pow Nat.prime_two]; norm_num [Finset.sum_range_succ]
  have h := unified_famb (E := 1) (k := 4) (t := 1) (V := P) (∅ : Finset ℕ)
    ({()} : Finset Unit) (fun _ => 6 * sigma 1 P) (fun _ => 6) (by norm_num) (by positivity)
    (Nat.Coprime.pow_right _ (by norm_num)) (Nat.coprime_one_right _) (Nat.coprime_one_right P)
    (by simp)
    (by intro i _; rw [s16]; exact ⟨31, by ring⟩)
    (by intro i _; exact ⟨6 * (8 * s), by rw [hs]; ring⟩)
    (by
      intro i _ w hw
      rw [one_mul]
      refine six_dvd_sigma ?_
      have hw' : 6 * sigma 1 P - 1 * (4 * 1) * P = 4 * w := hw
      omega)
    (by
      intro i _ q hq hqK
      have hq2 : q = 2 := by
        have : q ∣ 2 ^ 2 := by simpa using hqK
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow this)
      subst hq2
      exact Or.inr (Or.inl ⟨by norm_num, ⟨6 * (4 * s), by rw [hs]; ring⟩⟩))
    (by intro x hx; simp at hx)
    (by intro i _; exact Nat.Coprime.mul_left c6 hc)
    (by intro i _; show 1 * (4 * 1) * P < 6 * sigma 1 P; omega)
  simpa using h

/-- **Every `n = 2 p^k`** (`p` an odd prime, `k ≥ 1`) has a witness. -/
theorem two_mul_prime_pow_all {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * p ^ k ∣ sigma 1 (m * (2 * p ^ k)) := by
  by_cases hex : Odd k ∧ p ∣ 2 ^ (2 * 1 + 1) - 1 ∧ 2 ^ (1 + 1) ∣ sigma 1 (p ^ k)
  · obtain ⟨⟨t, rfl⟩, hpd, _⟩ := hex
    have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (by simpa using hpd)
    subst hp7
    exact two_mul_seven_pow_odd
  · have h := two_pow_mul_prime_pow_all (a := 1) le_rfl hp hp2 hk hex
    simpa using h

/-- **Every `n = 4 p^k`** (`p` an odd prime, `k ≥ 1`) has a witness. -/
theorem four_mul_prime_pow_all {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ m + 4 * p ^ k ∣ sigma 1 (m * (4 * p ^ k)) := by
  by_cases hex : Odd k ∧ p ∣ 2 ^ (2 * 2 + 1) - 1 ∧ 2 ^ (2 + 1) ∣ sigma 1 (p ^ k)
  · obtain ⟨⟨t, rfl⟩, hpd, _⟩ := hex
    have hp31 : p = 31 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (by simpa using hpd)
    subst hp31
    exact four_mul_31_pow_odd
  · have h := two_pow_mul_prime_pow_all (a := 2) (by norm_num) hp hp2 hk hex
    simpa using h

end A248008.PP

#print axioms A248008.PP.two_mul_prime_pow_all
#print axioms A248008.PP.four_mul_prime_pow_all
