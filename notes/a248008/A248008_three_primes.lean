import Master
import Merge
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A248008 for `n = p q r` with all three primes `≡ 2 (mod 3)`

A prime `y ≡ 2 (mod 3)` never divides `x² + x + 1 = σ(x²)`.  So for such primes there are no
"second-order" coincidences, and the canonical merge set always works:

* no collision: Lemma A (`m = σ(n) - n`);
* one merged prime: `merge_triple`;
* two merged primes (`p q ∣ r + 1`): pigeonhole over the three options `D₀, 2 D₀, 3 D₀` with
  `D₀ = σ(p²) σ(q²) (r + 1)/6`.

`three_primes_two_mod_three`: every such `n` has a witness, with no exception.
-/

open ArithmeticFunction

namespace A248008

/-- A prime `y ≡ 2 (mod 3)` does not divide `x² + x + 1`. -/
lemma not_dvd_cyclo_three {y x : ℕ} (hy : y.Prime) (hy3 : y % 3 = 2) : ¬ y ∣ x ^ 2 + x + 1 := by
  intro hd
  haveI := Fact.mk hy
  have h0 : ((x : ZMod y)) ^ 2 + x + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ 2 + x + 1) y).2 hd
    push_cast at h; exact h
  have hx3 : (x : ZMod y) ^ 3 = 1 := by linear_combination ((x : ZMod y) - 1) * h0
  have hxne : (x : ZMod y) ≠ 0 := by
    intro h
    rw [h] at hx3
    simp at hx3
  have hfer : (x : ZMod y) ^ (y - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne
  obtain ⟨k, hk⟩ : ∃ k, y - 1 = 3 * k + 1 := ⟨(y - 1) / 3, by omega⟩
  rw [hk, pow_succ, pow_mul, hx3, one_pow, one_mul] at hfer
  rw [hfer] at h0
  have h3 : ((3 : ℕ) : ZMod y) = 0 := by push_cast; linear_combination h0
  have hdvd := (ZMod.natCast_eq_zero_iff 3 y).1 h3
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hy2 := hy.two_le
  interval_cases y
  · omega
  · omega

lemma not_dvd_succ_self {y : ℕ} (hy : 2 ≤ y) : ¬ y ∣ y + 1 := fun h => by
  have := (Nat.dvd_add_right (dvd_refl y)).1 h
  have := Nat.le_of_dvd one_pos this
  omega

/-- A larger number cannot divide the successor of a smaller one (both at least `3`, distinct). -/
lemma not_dvd_succ_of_lt {a b : ℕ} (hab : a < b) (ha : 2 ≤ a) : ¬ b ∣ a + 1 ∨ b = a + 1 := by
  by_cases h : b ∣ a + 1
  · right
    have := Nat.le_of_dvd (by omega) h
    omega
  · left; exact h

set_option maxHeartbeats 3000000 in
/-- Two merged primes: `p q ∣ r + 1`, all three `≡ 2 (mod 3)`, with a free cofactor `E ≤ 4`. -/
theorem three_primes_two_merged_E {E p q r : ℕ} (hE : 0 < E) (hE4 : E ≤ 4)
    (hEpq : Nat.Coprime (p * q) E) (hEr : Nat.Coprime r E)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) (hr3 : r % 3 = 2) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hr2 : r ≠ 2) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (h1 : p ∣ r + 1) (h2 : q ∣ r + 1) :
    ∃ m : ℕ, 0 < m ∧ m + E * (p * q * r) ∣ sigma 1 (m * (E * (p * q * r))) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    rw [not_le] at h
    interval_cases p <;> omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    by_contra h
    rw [not_le] at h
    interval_cases q <;> omega
  have hrodd := hr.odd_of_ne_two hr2
  obtain ⟨u, hu⟩ : ∃ u, r + 1 = 6 * u := by
    obtain ⟨k, hk⟩ := hrodd
    exact ⟨(r + 1) / 6, by omega⟩
  have hr2' := hr.two_le
  have hu1 : 1 ≤ u := by omega
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cp6 : Nat.Coprime p 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    refine Nat.Coprime.mul_right ((hp.coprime_iff_not_dvd).2 ?_) ((hp.coprime_iff_not_dvd).2 ?_)
    · intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    · intro h
      have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 h
      omega
  have cq6 : Nat.Coprime q 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    refine Nat.Coprime.mul_right ((hq.coprime_iff_not_dvd).2 ?_) ((hq.coprime_iff_not_dvd).2 ?_)
    · intro h; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
    · intro h
      have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).1 h
      omega
  have hpu : p ∣ u := by
    rw [hu] at h1; exact cp6.dvd_of_dvd_mul_left h1
  have hqu : q ∣ u := by
    rw [hu] at h2; exact cq6.dvd_of_dvd_mul_left h2
  have hpqu : p * q ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd cpq hpu hqu
  have hsr : sigma 1 r = r + 1 := by rw [sigma_one_apply, hr.sum_divisors]
  have hsK : sigma 1 (p * q * (p * q * 1)) = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
    rw [show p * q * (p * q * 1) = p ^ 2 * q ^ 2 by ring,
      isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow _ _ cpq),
      sigma_prime_sq' hp, sigma_prime_sq' hq]
  have crp : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 (Ne.symm hpr)
  have crq : Nat.Coprime r q := (Nat.coprime_primes hr hq).2 (Ne.symm hqr)
  set D0 := (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * u with hD0
  have hres := unified_merge_H (E := E) (k := p * q) (t := 1) (V := r) (D0 := D0) (L := 6)
    ({p, q} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
    (by
      rw [Finset.card_pair hpq]; decide)
    (Nat.mul_pos hp.pos hq.pos)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx h hh h' hh' hlt hdvd
      have hx5 : 5 ≤ x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hpos : 0 < h' - h := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
    (by
      rw [mul_one]
      exact Nat.Coprime.mul_left crp.symm crq.symm)
    (by rw [mul_one]; exact hEpq) hEr
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by
      intro x hx hd
      -- x² ∣ E p q r is impossible for x ∈ {p, q}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have cpE : Nat.Coprime p E := Nat.Coprime.coprime_mul_right hEpq
      have cqE : Nat.Coprime q E := Nat.Coprime.coprime_mul_left hEpq
      rcases hx with rfl | rfl
      · have h' : x * x ∣ x * (E * q * r) := by
          rw [← pow_two, show x * (E * q * r) = E * (x * q * 1) * r by ring]; exact hd
        have h'' : x ∣ E * q * r := Nat.dvd_of_mul_dvd_mul_left hp.pos h'
        rcases (hp.dvd_mul).1 h'' with h3 | h3
        · rcases (hp.dvd_mul).1 h3 with h4 | h4
          · exact hp.one_lt.ne' (Nat.dvd_one.1 (cpE ▸ Nat.dvd_gcd (dvd_refl x) h4))
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h4)
        · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).1 h3)
      · have h' : x * x ∣ x * (E * p * r) := by
          rw [← pow_two, show x * (E * p * r) = E * (p * x * 1) * r by ring]; exact hd
        have h'' : x ∣ E * p * r := Nat.dvd_of_mul_dvd_mul_left hq.pos h'
        rcases (hq.dvd_mul).1 h'' with h3 | h3
        · rcases (hq.dvd_mul).1 h3 with h4 | h4
          · exact hq.one_lt.ne' (Nat.dvd_one.1 (cqE ▸ Nat.dvd_gcd (dvd_refl x) h4))
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h4).symm
        · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).1 h3))
    (by
      rw [hsK, hsr, hu, hD0]
      exact dvd_of_eq (by ring))
    (by
      rw [hD0]; exact Dvd.dvd.mul_left hpqu _)
    (by
      intro x hx hxd
      right
      refine ⟨fun h => hx.one_lt.ne' (Nat.dvd_one.1 h), Or.inl ?_⟩
      rw [mul_one] at hxd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (hx.dvd_mul).1 hxd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hp).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hx hq).1 h))
    (by
      have e : D0 * 6 = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * (r + 1) := by rw [hD0, hu]; ring
      rw [e]
      refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
      · exact ((hr.coprime_iff_not_dvd).2 (not_dvd_cyclo_three hr hr3)).symm
      · exact ((hr.coprime_iff_not_dvd).2 (not_dvd_cyclo_three hr hr3)).symm
      · exact ((hr.coprime_iff_not_dvd).2 (not_dvd_succ_self hr.two_le)).symm)
    (by
      -- E p q r < σ(p²) σ(q²) u, using E ≤ 4 and p, q ≥ 5
      have e : E * (p * q * 1) * r = E * (p * q * r) := by ring
      rw [e, hD0]
      have h6 : 6 * (E * (p * q * r)) < 6 * ((p ^ 2 + p + 1) * (q ^ 2 + q + 1) * u) := by
        have e2 : 6 * ((p ^ 2 + p + 1) * (q ^ 2 + q + 1) * u) =
            (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * (r + 1) := by rw [hu]; ring
        rw [e2]
        have hA : 5 * p ≤ p ^ 2 + p + 1 := by nlinarith
        have hB : 5 * q ≤ q ^ 2 + q + 1 := by nlinarith
        have hAB : 5 * p * (5 * q) ≤ (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := Nat.mul_le_mul hA hB
        have hpqpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
        have hEle : 6 * E ≤ 24 := by omega
        calc 6 * (E * (p * q * r)) = 6 * E * (p * q * r) := by ring
          _ ≤ 24 * (p * q * r) := Nat.mul_le_mul_right _ hEle
          _ < 25 * (p * q) * (r + 1) := by nlinarith
          _ = 5 * p * (5 * q) * (r + 1) := by ring
          _ ≤ (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * (r + 1) := Nat.mul_le_mul_right _ hAB
      omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  have e : E * (p * q * 1) * r = E * (p * q * r) := by ring
  rw [e] at hm
  exact hm

/-- Two merged primes, no cofactor. -/
theorem three_primes_two_merged {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) (hr3 : r % 3 = 2) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hr2 : r ≠ 2) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (h1 : p ∣ r + 1) (h2 : q ∣ r + 1) :
    ∃ m : ℕ, 0 < m ∧ m + p * q * r ∣ sigma 1 (m * (p * q * r)) := by
  have := three_primes_two_merged_E (E := 1) one_pos (by norm_num) (by simp) (by simp)
    hp hq hr hp3 hq3 hr3 hp2 hq2 hr2 hpq hpr hqr h1 h2
  rw [one_mul] at this; exact this

/-- **Every `n = p q r`** with `p < q < r` primes, all `≡ 2 (mod 3)`, has a witness. -/
theorem three_primes_two_mod_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) (hr3 : r % 3 = 2) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hr2 : r ≠ 2) (hpq : p < q) (hqr : q < r) :
    ∃ m : ℕ, 0 < m ∧ m + p * q * r ∣ sigma 1 (m * (p * q * r)) := by
  have hp2' := hp.two_le
  have hq2' := hq.two_le
  have hpodd := hp.odd_of_ne_two hp2
  have hqodd := hq.odd_of_ne_two hq2
  have hrodd := hr.odd_of_ne_two hr2
  -- a larger odd prime never divides (smaller prime) + 1
  have big : ∀ {a b : ℕ}, a < b → Odd a → Odd b → 2 ≤ a → ¬ b ∣ a + 1 := by
    intro a b hab ha hb ha2 h
    have := Nat.le_of_dvd (by omega) h
    have hba : b = a + 1 := by omega
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    omega
  have hqp : ¬ q ∣ p + 1 := big hpq hpodd hqodd hp2'
  have hrp : ¬ r ∣ p + 1 := big (lt_trans hpq hqr) hpodd hrodd hp2'
  have hrq : ¬ r ∣ q + 1 := big hqr hqodd hrodd hq2'
  by_cases c3 : q ∣ r + 1
  · by_cases c2 : p ∣ r + 1
    · exact three_primes_two_merged hp hq hr hp3 hq3 hr3 hp2 hq2 hr2 (ne_of_lt hpq)
        (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr) c2 c3
    · -- merge q alone: V = p r
      have := merge_triple (E := 1) (x := q) (y := p) (z := r) hq hp hr hq2 hp2
        (ne_of_gt hpq) (ne_of_lt hqr) (ne_of_lt (lt_trans hpq hqr)) one_pos (by omega)
        (fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)) (fun h => hr.one_lt.ne' (Nat.dvd_one.1 h))
        (Dvd.dvd.mul_left c3 _) c2 hrp
        (not_dvd_cyclo_three hp hp3) (not_dvd_cyclo_three hr hr3)
      obtain ⟨m, hm0, hm⟩ := this
      refine ⟨m, hm0, ?_⟩
      have e : 1 * q * (p * r) = p * q * r := by ring
      rw [e] at hm; exact hm
  · by_cases c12 : p ∣ (q + 1) * (r + 1)
    · -- merge p alone: V = q r
      have := merge_triple (E := 1) (x := p) (y := q) (z := r) hp hq hr hp2 hq2
        (ne_of_lt hpq) (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr) one_pos (by omega)
        (fun h => hq.one_lt.ne' (Nat.dvd_one.1 h)) (fun h => hr.one_lt.ne' (Nat.dvd_one.1 h))
        c12 c3 hrq
        (not_dvd_cyclo_three hq hq3) (not_dvd_cyclo_three hr hr3)
      obtain ⟨m, hm0, hm⟩ := this
      refine ⟨m, hm0, ?_⟩
      have e : 1 * p * (q * r) = p * q * r := by ring
      rw [e] at hm; exact hm
    · -- no collision at all: Lemma A in the form of `saturated_merge` with K = 1
      have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (ne_of_lt hpq)
      have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 (ne_of_lt (lt_trans hpq hqr))
      have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (ne_of_lt hqr)
      have hs : sigma 1 (p * q * r) = (p + 1) * (q + 1) * (r + 1) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left cpr cqr),
          isMultiplicative_sigma.map_mul_of_coprime cpq, sigma_one_apply, sigma_one_apply,
          sigma_one_apply, hp.sum_divisors, hq.sum_divisors, hr.sum_divisors]
      have hpc : ¬ p ∣ q + 1 := fun h => c12 (Dvd.dvd.mul_right h _)
      have hpc' : ¬ p ∣ r + 1 := fun h => c12 (Dvd.dvd.mul_left h _)
      have cp : ∀ {u : ℕ}, ¬ p ∣ u → Nat.Coprime p u := fun h => (hp.coprime_iff_not_dvd).2 h
      have cq : ∀ {u : ℕ}, ¬ q ∣ u → Nat.Coprime q u := fun h => (hq.coprime_iff_not_dvd).2 h
      have cr : ∀ {u : ℕ}, ¬ r ∣ u → Nat.Coprime r u := fun h => (hr.coprime_iff_not_dvd).2 h
      have hres := saturated_merge (K := 1) (V := p * q * r) one_pos
        (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
        (by have := hr.two_le; nlinarith [Nat.mul_pos hp.pos hq.pos])
        (Nat.coprime_one_left _)
        (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')
        (by
          have h1 : sigma 1 (1 ^ 2) = 1 := by simp
          rw [h1, one_mul, hs]
          refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
          · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (cp (not_dvd_succ_self hp.two_le)) (cp hpc)) (cp hpc')
          · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (cq hqp) (cq (not_dvd_succ_self hq.two_le))) (cq c3)
          · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (cr hrp) (cr hrq)) (cr (not_dvd_succ_self hr.two_le)))
      obtain ⟨m, hm0, hm⟩ := hres
      refine ⟨m, hm0, ?_⟩
      rw [one_mul] at hm; exact hm

/-- **Every `n = 2 p q r`** with `p < q < r` primes, all `≡ 2 (mod 3)`, has a witness. -/
theorem two_three_primes_two_mod_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) (hr3 : r % 3 = 2) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hr2 : r ≠ 2) (hpq : p < q) (hqr : q < r) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * (p * q * r) ∣ sigma 1 (m * (2 * (p * q * r))) := by
  have hp2' := hp.two_le
  have hq2' := hq.two_le
  have hpodd := hp.odd_of_ne_two hp2
  have hqodd := hq.odd_of_ne_two hq2
  have hrodd := hr.odd_of_ne_two hr2
  have hp5 : 5 ≤ p := by
    by_contra h
    rw [not_le] at h
    interval_cases p <;> omega
  have big : ∀ {a b : ℕ}, a < b → Odd a → Odd b → 2 ≤ a → ¬ b ∣ a + 1 := by
    intro a b hab ha hb ha2 h
    have := Nat.le_of_dvd (by omega) h
    have hba : b = a + 1 := by omega
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    omega
  have hqp : ¬ q ∣ p + 1 := big hpq hpodd hqodd hp2'
  have hrp : ¬ r ∣ p + 1 := big (lt_trans hpq hqr) hpodd hrodd hp2'
  have hrq : ¬ r ∣ q + 1 := big hqr hqodd hrodd hq2'
  have np2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  have nq2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
  have nr2 : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  have c2p : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).2 np2
  have c2q : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd).2 nq2
  have c2r : Nat.Coprime r 2 := (hr.coprime_iff_not_dvd).2 nr2
  by_cases c3 : q ∣ r + 1
  · by_cases c2 : p ∣ r + 1
    · exact three_primes_two_merged_E (E := 2) (by norm_num) (by norm_num)
        (Nat.Coprime.mul_left c2p c2q) c2r hp hq hr hp3 hq3 hr3 hp2 hq2 hr2 (ne_of_lt hpq)
        (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr) c2 c3
    · have := merge_triple (E := 2) (x := q) (y := p) (z := r) hq hp hr hq2 hp2
        (ne_of_gt hpq) (ne_of_lt hqr) (ne_of_lt (lt_trans hpq hqr)) (by norm_num) (by omega)
        np2 nr2 (Dvd.dvd.mul_left c3 _) c2 hrp
        (not_dvd_cyclo_three hp hp3) (not_dvd_cyclo_three hr hr3)
      obtain ⟨m, hm0, hm⟩ := this
      refine ⟨m, hm0, ?_⟩
      have e : 2 * q * (p * r) = 2 * (p * q * r) := by ring
      rw [e] at hm; exact hm
  · by_cases c12 : p ∣ (q + 1) * (r + 1)
    · have := merge_triple (E := 2) (x := p) (y := q) (z := r) hp hq hr hp2 hq2
        (ne_of_lt hpq) (ne_of_lt (lt_trans hpq hqr)) (ne_of_lt hqr) (by norm_num) (by omega)
        nq2 nr2 c12 c3 hrq
        (not_dvd_cyclo_three hq hq3) (not_dvd_cyclo_three hr hr3)
      obtain ⟨m, hm0, hm⟩ := this
      refine ⟨m, hm0, ?_⟩
      have e : 2 * p * (q * r) = 2 * (p * q * r) := by ring
      rw [e] at hm; exact hm
    · -- no collision: saturate 2, m = 7 σ(p q r) - 2 p q r (7 ≡ 1 mod 3 is none of the primes)
      have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (ne_of_lt hpq)
      have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 (ne_of_lt (lt_trans hpq hqr))
      have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (ne_of_lt hqr)
      have hs : sigma 1 (p * q * r) = (p + 1) * (q + 1) * (r + 1) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left cpr cqr),
          isMultiplicative_sigma.map_mul_of_coprime cpq, sigma_one_apply, sigma_one_apply,
          sigma_one_apply, hp.sum_divisors, hq.sum_divisors, hr.sum_divisors]
      have hs4 : sigma 1 (2 ^ 2) = 7 := by decide
      have p7 : Nat.Prime 7 := by norm_num
      have hpc : ¬ p ∣ q + 1 := fun h => c12 (Dvd.dvd.mul_right h _)
      have hpc' : ¬ p ∣ r + 1 := fun h => c12 (Dvd.dvd.mul_left h _)
      have n7 : ∀ {x : ℕ}, x.Prime → x % 3 = 2 → ¬ x ∣ 7 := by
        intro x hx hx3 h
        have := (Nat.prime_dvd_prime_iff_eq hx p7).1 h
        omega
      have cp : ∀ {u : ℕ}, ¬ p ∣ u → Nat.Coprime p u := fun h => (hp.coprime_iff_not_dvd).2 h
      have cq : ∀ {u : ℕ}, ¬ q ∣ u → Nat.Coprime q u := fun h => (hq.coprime_iff_not_dvd).2 h
      have cr : ∀ {u : ℕ}, ¬ r ∣ u → Nat.Coprime r u := fun h => (hr.coprime_iff_not_dvd).2 h
      refine saturated_merge (K := 2) (V := p * q * r) (by norm_num)
        (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
        (by have := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos; omega)
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right c2p.symm c2q.symm) c2r.symm) ?_ ?_
      · intro x hx hx2
        have : x = 2 := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 hx2
        subst this
        rw [hs4, hs]
        obtain ⟨a, ha⟩ := hpodd
        obtain ⟨b, hb⟩ := hqodd
        exact ⟨7 * ((a + 1) * (b + 1) * (r + 1)), by rw [ha, hb]; ring⟩
      · rw [hs4, hs]
        refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
        · exact Nat.Coprime.mul_right (cp (n7 hp hp3)) (Nat.Coprime.mul_right
            (Nat.Coprime.mul_right (cp (not_dvd_succ_self hp.two_le)) (cp hpc)) (cp hpc'))
        · exact Nat.Coprime.mul_right (cq (n7 hq hq3)) (Nat.Coprime.mul_right
            (Nat.Coprime.mul_right (cq hqp) (cq (not_dvd_succ_self hq.two_le))) (cq c3))
        · exact Nat.Coprime.mul_right (cr (n7 hr hr3)) (Nat.Coprime.mul_right
            (Nat.Coprime.mul_right (cr hrp) (cr hrq)) (cr (not_dvd_succ_self hr.two_le)))

/-- **One merged prime, any number of prime factors.** `n = E · x · V` with `x` an odd prime,
`x ∣ σ(V)`, `2 ∣ σ(V)`, `gcd(V, σ(V)) = 1`, `2E ≤ x`, and every prime factor of `V` is
`≡ 2 (mod 3)`.  Then `n` has a witness: the coprimality of `V` with `σ(x²)` is automatic.
`E` is arbitrary (coprime to `V`). -/
theorem merge_one_class {E x V : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hE : 0 < E) (hV : 0 < V)
    (hEx : 2 * E ≤ x) (hxV : ¬ x ∣ V) (hVE : Nat.Coprime V E)
    (hxs : x ∣ sigma 1 V) (h2s : 2 ∣ sigma 1 V) (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ y : ℕ, y.Prime → y ∣ V → y % 3 = 2) :
    ∃ m : ℕ, 0 < m ∧ m + E * x * V ∣ sigma 1 (m * (E * x * V)) := by
  have hxE : ¬ x ∣ E := fun h => by
    have := Nat.le_of_dvd hE h; omega
  have hVx : Nat.Coprime V (x ^ 2 + x + 1) := by
    refine Nat.coprime_of_dvd ?_
    intro y hy hyV hyx
    exact not_dvd_cyclo_three hy (hcl y hy hyV) hyx
  refine merge_one hx hx2 hxE hxV hVE hxs h2s hVs hVx ?_
  have hVle : V ≤ sigma 1 V := self_le_sigma hV
  have h1 : 2 * (E * x * V) ≤ x * x * V := by
    calc 2 * (E * x * V) = (2 * E) * (x * V) := by ring
      _ ≤ x * (x * V) := Nat.mul_le_mul_right _ hEx
      _ = x * x * V := by ring
  have h2 : x * x * V < (x ^ 2 + x + 1) * sigma 1 V := by
    have hxx : x * x < x ^ 2 + x + 1 := by nlinarith [hx.pos]
    calc x * x * V < (x ^ 2 + x + 1) * V := Nat.mul_lt_mul_of_pos_right hxx hV
      _ ≤ (x ^ 2 + x + 1) * sigma 1 V := Nat.mul_le_mul_left _ hVle
  omega

set_option maxHeartbeats 3000000 in
/-- **Two merged primes, any collision-free `V` in the class.** `n = E · p q · V`, `p, q` primes
`≡ 2 (mod 3)`, every prime of `V` is `≡ 2 (mod 3)`, `gcd(V, σ(V)) = 1`, `σ(V) = 6u` with
`p q ∣ u`, and `6E ≤ p q`.  One of `D₀, 2D₀, 3D₀` minus `n` is a witness,
`D₀ = σ(p²) σ(q²) u`.  `E` is otherwise arbitrary: surplus colliding primes can be put there. -/
theorem two_merged_class {E p q V u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hE : 0 < E) (hV : 0 < V) (hpV : ¬ p ∣ V) (hqV : ¬ q ∣ V)
    (hEpq : Nat.Coprime (p * q) E) (hVE : Nat.Coprime V E)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ y : ℕ, y.Prime → y ∣ V → y % 3 = 2)
    (hu : sigma 1 V = 6 * u) (hpqu : p * q ∣ u) (hsz : 6 * E ≤ p * q) :
    ∃ m : ℕ, 0 < m ∧ m + E * (p * q * V) ∣ sigma 1 (m * (E * (p * q * V))) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    rw [not_le] at h
    interval_cases p <;> omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    by_contra h
    rw [not_le] at h
    interval_cases q <;> omega
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cpV : Nat.Coprime p V := (hp.coprime_iff_not_dvd).2 hpV
  have cqV : Nat.Coprime q V := (hq.coprime_iff_not_dvd).2 hqV
  have cpE : Nat.Coprime p E := Nat.Coprime.coprime_mul_right hEpq
  have cqE : Nat.Coprime q E := Nat.Coprime.coprime_mul_left hEpq
  have hsK : sigma 1 (p * q * (p * q * 1)) = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
    rw [show p * q * (p * q * 1) = p ^ 2 * q ^ 2 by ring,
      isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow _ _ cpq),
      sigma_prime_sq' hp, sigma_prime_sq' hq]
  have hVcyc : ∀ x : ℕ, Nat.Coprime V (x ^ 2 + x + 1) := by
    intro x
    refine Nat.coprime_of_dvd ?_
    intro y hy hyV hyx
    exact not_dvd_cyclo_three hy (hcl y hy hyV) hyx
  set D0 := (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * u with hD0
  have hres := unified_merge_H (E := E) (k := p * q) (t := 1) (V := V) (D0 := D0) (L := 6)
    ({p, q} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
    (by rw [Finset.card_pair hpq]; decide)
    (Nat.mul_pos hp.pos hq.pos)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx h hh h' hh' hlt hdvd
      have hx5 : 5 ≤ x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hpos : 0 < h' - h := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
    (by rw [mul_one]; exact Nat.Coprime.mul_left cpV cqV)
    (by rw [mul_one]; exact hEpq) hVE
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by
      intro x hx hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have h' : x * x ∣ x * (E * q * V) := by
          rw [← pow_two, show x * (E * q * V) = E * (x * q * 1) * V by ring]; exact hd
        have h'' : x ∣ E * q * V := Nat.dvd_of_mul_dvd_mul_left hp.pos h'
        rcases (hp.dvd_mul).1 h'' with h3 | h3
        · rcases (hp.dvd_mul).1 h3 with h4 | h4
          · exact hp.one_lt.ne' (Nat.dvd_one.1 (cpE ▸ Nat.dvd_gcd (dvd_refl x) h4))
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h4)
        · exact hpV h3
      · have h' : x * x ∣ x * (E * p * V) := by
          rw [← pow_two, show x * (E * p * V) = E * (p * x * 1) * V by ring]; exact hd
        have h'' : x ∣ E * p * V := Nat.dvd_of_mul_dvd_mul_left hq.pos h'
        rcases (hq.dvd_mul).1 h'' with h3 | h3
        · rcases (hq.dvd_mul).1 h3 with h4 | h4
          · exact hq.one_lt.ne' (Nat.dvd_one.1 (cqE ▸ Nat.dvd_gcd (dvd_refl x) h4))
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h4).symm
        · exact hqV h3)
    (by rw [hsK, hu, hD0]; exact dvd_of_eq (by ring))
    (by rw [hD0]; exact Dvd.dvd.mul_left hpqu _)
    (by
      intro x hx hxd
      right
      refine ⟨fun h => hx.one_lt.ne' (Nat.dvd_one.1 h), Or.inl ?_⟩
      rw [mul_one] at hxd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (hx.dvd_mul).1 hxd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hp).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hx hq).1 h))
    (by
      have e : D0 * 6 = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * sigma 1 V := by rw [hD0, hu]; ring
      rw [e]
      exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right (hVcyc p) (hVcyc q)) hVs).symm)
    (by
      have e : E * (p * q * 1) * V = E * (p * q * V) := by ring
      rw [e, hD0]
      have hVle : V ≤ sigma 1 V := self_le_sigma hV
      have h6 : 6 * (E * (p * q * V)) < 6 * ((p ^ 2 + p + 1) * (q ^ 2 + q + 1) * u) := by
        have e2 : 6 * ((p ^ 2 + p + 1) * (q ^ 2 + q + 1) * u) =
            (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * sigma 1 V := by rw [hu]; ring
        rw [e2]
        have hA : p * p < p ^ 2 + p + 1 := by nlinarith
        have hB : q * q ≤ q ^ 2 + q + 1 := by nlinarith
        have hpqpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
        have hAB : p * q * (p * q) < (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
          calc p * q * (p * q) = p * p * (q * q) := by ring
            _ < (p ^ 2 + p + 1) * (q * q) :=
                Nat.mul_lt_mul_of_pos_right hA (Nat.mul_pos hq.pos hq.pos)
            _ ≤ (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := Nat.mul_le_mul_left _ hB
        calc 6 * (E * (p * q * V)) = 6 * E * (p * q) * V := by ring
          _ ≤ p * q * (p * q) * V :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsz)
          _ < (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * V := Nat.mul_lt_mul_of_pos_right hAB hV
          _ ≤ (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * sigma 1 V := Nat.mul_le_mul_left _ hVle
      omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  have e : E * (p * q * 1) * V = E * (p * q * V) := by ring
  rw [e] at hm
  exact hm

end A248008

#print axioms A248008.three_primes_two_mod_three
#print axioms A248008.two_three_primes_two_mod_three
#print axioms A248008.merge_one_class
#print axioms A248008.two_merged_class
