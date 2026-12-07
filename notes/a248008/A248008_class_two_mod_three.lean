import ClassAll
import TwoPQ
import PQR

/-!
# A248008: every squarefree `n > 1` whose prime factors are all `≡ 2 (mod 3)`

`class_two_mod_three`.  Odd `n`: `class_all_nat` (primes `≡ 5 (mod 6)`).  Even `n = 2 ∏ P`:
`class_even_all` when the primes other than the largest have product at least `12`; otherwise
`n = 2 q` (`a248008_two_mul_prime`) or `n = 2 p q` (`two_mul_prime_mul_prime`).
-/

open ArithmeticFunction

namespace A248008

/-- The even class in full: `n = 2 ∏ P`, `P` a nonempty finite set of primes `≡ 5 (mod 6)`. -/
theorem class_even_full (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * ∏ p ∈ P, p ∣ sigma 1 (m * (2 * ∏ p ∈ P, p)) := by
  classical
  by_cases h12 : 12 ≤ ∏ p ∈ P.erase (P.max' hne), p
  · exact class_even_all P hP h6 hne h12
  · obtain ⟨q, hq⟩ : ∃ q, q = P.max' hne := ⟨_, rfl⟩
    rw [← hq] at h12
    have hqP : q ∈ P := by rw [hq]; exact Finset.max'_mem P hne
    have hprod : ∏ p ∈ P, p = q * ∏ p ∈ P.erase q, p :=
      (Finset.mul_prod_erase P (fun z => z) hqP).symm
    rcases (P.erase q).eq_empty_or_nonempty with h0 | hne'
    · -- `n = 2 q`
      rw [hprod, h0, Finset.prod_empty, mul_one]
      exact a248008_two_mul_prime (hP q hqP)
    · obtain ⟨x, hx⟩ := hne'
      have hx6 := h6 x (Finset.mem_of_mem_erase hx)
      have e1 := Finset.mul_prod_erase (P.erase q) (fun z => z) hx
      have hrest : (P.erase q).erase x = ∅ := by
        by_contra hcon
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hcon
        have hyE := Finset.mem_of_mem_erase hy
        have h1 : y ∣ ∏ z ∈ (P.erase q).erase x, z := Finset.dvd_prod_of_mem (fun z => z) hy
        have h2 := Nat.le_of_dvd (Finset.prod_pos (fun z hz =>
          (hP z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).pos)) h1
        have hy6 := h6 y (Finset.mem_of_mem_erase hyE)
        have h3 : 5 * 5 ≤ x * ∏ z ∈ (P.erase q).erase x, z :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [e1] at h3
        omega
      have hE : ∏ p ∈ P.erase q, p = x := by
        rw [← e1, hrest, Finset.prod_empty, mul_one]
      rw [hprod, hE]
      have hxP := Finset.mem_of_mem_erase hx
      have hxq : x ≠ q := Finset.ne_of_mem_erase hx
      exact two_mul_prime_mul_prime (hP q hqP) (hP x hxP) (by have := h6 q hqP; omega)
        (by omega) (Ne.symm hxq)

/-- **Every squarefree `n > 1` whose prime factors are all `≡ 2 (mod 3)` has a witness.** -/
theorem class_two_mod_three (n : ℕ) (hn : Squarefree n) (h1 : 1 < n)
    (h3 : ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  classical
  by_cases h2 : 2 ∣ n
  · obtain ⟨n', rfl⟩ := h2
    have hn'sq : Squarefree n' := Squarefree.of_mul_right hn
    have h2n' : ¬ 2 ∣ n' := by
      intro h
      obtain ⟨k, rfl⟩ := h
      have hd : (2 : ℕ) * 2 ∣ 2 * (2 * k) := ⟨k, by ring⟩
      have hu := hn 2 hd
      exact absurd (Nat.isUnit_iff.1 hu) (by norm_num)
    have h6 : ∀ p : ℕ, p.Prime → p ∣ n' → p % 6 = 5 := by
      intro p hp hpd
      have hp3 := h3 p hp (Dvd.dvd.mul_left hpd 2)
      rcases hp.eq_two_or_odd with h | h
      · rw [h] at hpd; exact absurd hpd h2n'
      · omega
    by_cases hn'1 : n' = 1
    · subst hn'1
      exact ⟨1, one_pos, by decide⟩
    · have hres := class_even_full n'.primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
        (fun p hp => h6 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.nonempty_primeFactors.2 (by omega))
      rwa [Nat.prod_primeFactors_of_squarefree hn'sq] at hres
  · exact class_all_nat n hn h1 (fun p hp hpd => by
      have hp3 := h3 p hp hpd
      rcases hp.eq_two_or_odd with h | h
      · rw [h] at hpd; exact absurd hpd h2
      · omega)

/-- Multiples of `3` in full: `n = 3 ∏ P`, `P` a nonempty finite set of primes `≡ 5 (mod 6)`.
`class_three_all` when the primes other than the largest have product at least `18`; otherwise
`n = 3 q` (`a248008_odd_semiprime`) or `n = 3 x q` (`PQR.a248008_three_odd_primes`, whose three
exceptional configurations cannot occur here). -/
theorem class_three_full (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + 3 * ∏ p ∈ P, p ∣ sigma 1 (m * (3 * ∏ p ∈ P, p)) := by
  classical
  by_cases h18 : 18 ≤ ∏ p ∈ P.erase (P.max' hne), p
  · exact class_three_all P hP h6 hne h18
  · obtain ⟨q, hq⟩ : ∃ q, q = P.max' hne := ⟨_, rfl⟩
    rw [← hq] at h18
    have hqP : q ∈ P := by rw [hq]; exact Finset.max'_mem P hne
    have hq6 := h6 q hqP
    have hprod : ∏ p ∈ P, p = q * ∏ p ∈ P.erase q, p :=
      (Finset.mul_prod_erase P (fun z => z) hqP).symm
    rcases (P.erase q).eq_empty_or_nonempty with h0 | hne'
    · -- `n = 3 q`
      rw [hprod, h0, Finset.prod_empty, mul_one]
      exact a248008_odd_semiprime Nat.prime_three (hP q hqP) (by norm_num) (by omega)
    · obtain ⟨x, hx⟩ := hne'
      have hx6 := h6 x (Finset.mem_of_mem_erase hx)
      have e1 := Finset.mul_prod_erase (P.erase q) (fun z => z) hx
      have hrest : (P.erase q).erase x = ∅ := by
        by_contra hcon
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hcon
        have hyE := Finset.mem_of_mem_erase hy
        have h1 : y ∣ ∏ z ∈ (P.erase q).erase x, z := Finset.dvd_prod_of_mem (fun z => z) hy
        have h2 := Nat.le_of_dvd (Finset.prod_pos (fun z hz =>
          (hP z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).pos)) h1
        have hy6 := h6 y (Finset.mem_of_mem_erase hyE)
        have h3 : 5 * 5 ≤ x * ∏ z ∈ (P.erase q).erase x, z :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [e1] at h3
        omega
      have hE : ∏ p ∈ P.erase q, p = x := by
        rw [← e1, hrest, Finset.prod_empty, mul_one]
      rw [hprod, hE]
      have hxP := Finset.mem_of_mem_erase hx
      have hxq : x ≠ q := Finset.ne_of_mem_erase hx
      have hxle : x ≤ q := by rw [hq]; exact Finset.le_max' P x hxP
      have hxlt : x < q := lt_of_le_of_ne hxle hxq
      have e13 : (3 : ℕ) ^ 2 + 3 + 1 = 13 := by norm_num
      have h13 : Nat.Prime 13 := by norm_num
      have e : 3 * (q * x) = 3 * x * q := by ring
      rw [e]
      refine PQR.a248008_three_odd_primes Nat.prime_three (hP x hxP) (hP q hqP) (by norm_num)
        (by omega) hxlt ?_ ?_ ?_
      · rintro ⟨-, h9, -⟩
        obtain ⟨k, hk⟩ : ∃ k, x = 3 * k + 2 := ⟨x / 3, by omega⟩
        rw [hk] at h9
        have e9 : (3 * k + 2) ^ 2 + (3 * k + 2) + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by ring
        have h3d : 3 ∣ (3 * k + 2) ^ 2 + (3 * k + 2) + 1 := Dvd.dvd.trans (by norm_num) h9
        rw [e9] at h3d
        generalize 3 * k ^ 2 + 5 * k + 2 = t at h3d
        omega
      · rintro ⟨-, hd, -⟩
        rw [e13] at hd
        rcases (Nat.dvd_prime h13).1 hd with h | h <;> omega
      · rintro ⟨-, hd, -⟩
        rw [e13] at hd
        rcases (Nat.dvd_prime h13).1 hd with h | h <;> omega

/-- **Every odd squarefree `n > 1` whose prime factors are `3` or `≡ 2 (mod 3)` has a witness.** -/
theorem class_odd_three (n : ℕ) (hn : Squarefree n) (h1 : 1 < n) (hodd : ¬ 2 ∣ n)
    (h3 : ∀ p : ℕ, p.Prime → p ∣ n → p = 3 ∨ p % 3 = 2) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  classical
  by_cases h3n : 3 ∣ n
  · obtain ⟨n', rfl⟩ := h3n
    have hn'sq : Squarefree n' := Squarefree.of_mul_right hn
    have h3n' : ¬ 3 ∣ n' := by
      intro h
      obtain ⟨k, rfl⟩ := h
      have hd : (3 : ℕ) * 3 ∣ 3 * (3 * k) := ⟨k, by ring⟩
      have hu := hn 3 hd
      exact absurd (Nat.isUnit_iff.1 hu) (by norm_num)
    have h6 : ∀ p : ℕ, p.Prime → p ∣ n' → p % 6 = 5 := by
      intro p hp hpd
      have hpn : p ∣ 3 * n' := Dvd.dvd.mul_left hpd 3
      rcases h3 p hp hpn with h | h
      · rw [h] at hpd; exact absurd hpd h3n'
      · rcases hp.eq_two_or_odd with h2 | h2
        · rw [h2] at hpn; exact absurd hpn hodd
        · omega
    by_cases hn'1 : n' = 1
    · subst hn'1
      exact ⟨1, one_pos, by decide⟩
    · have hres := class_three_full n'.primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
        (fun p hp => h6 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.nonempty_primeFactors.2 (by omega))
      rwa [Nat.prod_primeFactors_of_squarefree hn'sq] at hres
  · exact class_all_nat n hn h1 (fun p hp hpd => by
      rcases h3 p hp hpd with h | h
      · rw [h] at hpd; exact absurd hpd h3n
      · rcases hp.eq_two_or_odd with h2 | h2
        · rw [h2] at hpd; exact absurd hpd hodd
        · omega)

end A248008


#print axioms A248008.class_even_full
#print axioms A248008.class_two_mod_three
#print axioms A248008.class_three_full
#print axioms A248008.class_odd_three
