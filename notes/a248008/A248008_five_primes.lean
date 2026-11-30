import ClassHelp

open ArithmeticFunction

namespace A248008

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 4000 in
theorem five_primes_two_mod_three {a b c d e : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime) (ha3 : a % 3 = 2) (hb3 : b % 3 = 2) (hc3 : c % 3 = 2) (hd3 : d % 3 = 2) (he3 : e % 3 = 2)
    (ha2 : a ≠ 2) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ∃ m : ℕ, 0 < m ∧ m + a * b * c * d * e ∣ sigma 1 (m * (a * b * c * d * e)) := by
  have two_a := ha.two_le
  have hb2 : b ≠ 2 := by omega
  have hc2 : c ≠ 2 := by omega
  have hd2 : d ≠ 2 := by omega
  have he2 : e ≠ 2 := by omega
  have ge5_a : 5 ≤ a := by
    by_contra h
    rw [not_le] at h
    interval_cases a <;> omega
  have oa := ha.odd_of_ne_two ha2
  have ob := hb.odd_of_ne_two hb2
  have oc := hc.odd_of_ne_two hc2
  have od := hd.odd_of_ne_two hd2
  have oe := he.odd_of_ne_two he2
  have ge11_b : 11 ≤ b := by obtain ⟨k, hk⟩ := ob; omega
  have ge11_c : 11 ≤ c := by obtain ⟨k, hk⟩ := oc; omega
  have ge11_d : 11 ≤ d := by obtain ⟨k, hk⟩ := od; omega
  have ge11_e : 11 ≤ e := by obtain ⟨k, hk⟩ := oe; omega
  have big : ∀ {x y : ℕ}, x < y → Odd x → Odd y → 2 ≤ x → ¬ y ∣ x + 1 := by
    intro x y hxy hx hy hx2 h
    have := Nat.le_of_dvd (by omega) h
    have hyx : y = x + 1 := by omega
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    omega
  have nd_ba : ¬ b ∣ a + 1 := big (by omega) oa ob (by omega)
  have nd_ca : ¬ c ∣ a + 1 := big (by omega) oa oc (by omega)
  have nd_da : ¬ d ∣ a + 1 := big (by omega) oa od (by omega)
  have nd_ea : ¬ e ∣ a + 1 := big (by omega) oa oe (by omega)
  have nd_cb : ¬ c ∣ b + 1 := big (by omega) ob oc (by omega)
  have nd_db : ¬ d ∣ b + 1 := big (by omega) ob od (by omega)
  have nd_eb : ¬ e ∣ b + 1 := big (by omega) ob oe (by omega)
  have nd_dc : ¬ d ∣ c + 1 := big (by omega) oc od (by omega)
  have nd_ec : ¬ e ∣ c + 1 := big (by omega) oc oe (by omega)
  have nd_ed : ¬ e ∣ d + 1 := big (by omega) od oe (by omega)
  have nd_aa : ¬ a ∣ a + 1 := not_dvd_succ_self ha.two_le
  have nd_bb : ¬ b ∣ b + 1 := not_dvd_succ_self hb.two_le
  have nd_cc : ¬ c ∣ c + 1 := not_dvd_succ_self hc.two_le
  have nd_dd : ¬ d ∣ d + 1 := not_dvd_succ_self hd.two_le
  have nd_ee : ¬ e ∣ e + 1 := not_dvd_succ_self he.two_le
  obtain ⟨wa, hwa⟩ := six_dvd_succ ha ha2 ha3
  have c6a := coprime_six ha ha2 ha3
  have k2a : Nat.Coprime a 2 := cop_of_not_dvd ha (prime_ne_dvd ha Nat.prime_two ha2)
  obtain ⟨wb, hwb⟩ := six_dvd_succ hb hb2 hb3
  have c6b := coprime_six hb hb2 hb3
  have k2b : Nat.Coprime b 2 := cop_of_not_dvd hb (prime_ne_dvd hb Nat.prime_two hb2)
  obtain ⟨wc, hwc⟩ := six_dvd_succ hc hc2 hc3
  have c6c := coprime_six hc hc2 hc3
  have k2c : Nat.Coprime c 2 := cop_of_not_dvd hc (prime_ne_dvd hc Nat.prime_two hc2)
  obtain ⟨wd, hwd⟩ := six_dvd_succ hd hd2 hd3
  have c6d := coprime_six hd hd2 hd3
  have k2d : Nat.Coprime d 2 := cop_of_not_dvd hd (prime_ne_dvd hd Nat.prime_two hd2)
  obtain ⟨we, hwe⟩ := six_dvd_succ he he2 he3
  have c6e := coprime_six he he2 he3
  have k2e : Nat.Coprime e 2 := cop_of_not_dvd he (prime_ne_dvd he Nat.prime_two he2)
  by_cases hK_d : d ∣ (e + 1)
  · -- d merged
    by_cases hK_c : c ∣ (e + 1)
    · -- c merged
      by_cases hK_b : b ∣ (e + 1)
      · -- b merged
        by_cases hK_a : a ∣ (e + 1)
        · -- a merged
          -- K = {a, b, c, d}, V = {e}
          have hsV : sigma 1 (e) = (e + 1) := by
            rw [sigma_prime' he]
          have hPi : (e + 1) = 6 * (we) := by rw [hwe]; try ring
          have hu_b : b ∣ we := by
            have h1 : b ∣ (e + 1) := hK_b.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6b h1)
          have hu_c : c ∣ we := by
            have h1 : c ∣ (e + 1) := hK_c.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6c h1)
          have hu_d : d ∣ we := by
            have h1 : d ∣ (e + 1) := hK_d.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6d h1)
          have hprod : ∏ x ∈ ({b, c, d} : Finset ℕ), x = b * c * d := by
            rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), Finset.prod_pair (by omega)]; ring
          have hres := class_merge (E := (a)) (V := e) (u := we) (L := 6)
            ({b, c, d} : Finset ℕ) ({1, 2, 3, 6} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            ⟨b, by simp⟩
            (lt_of_le_of_lt Finset.card_le_three (by decide))
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 11 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl | rfl <;> omega)
            he.pos
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes hb he).2 (by omega)) ((Nat.coprime_primes hc he).2 (by omega))) ((Nat.coprime_primes hd he).2 (by omega))))
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes hb ha).2 (by omega)) ((Nat.coprime_primes hc ha).2 (by omega))) ((Nat.coprime_primes hd ha).2 (by omega))))
            ((Nat.coprime_primes he ha).2 (by omega))
            (by rw [hsV]; exact (cop_of_not_dvd he nd_ee))
            (class_one he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 11 * 11 ≤ b * c := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 11 * 11 * a ≤ b * c * d := Nat.mul_le_mul h1 (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : (a) * ((∏ x ∈ ({b, c, d} : Finset ℕ), x) * (e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨1, by ring⟩)
          -- K = {b, c, d}, V = {a, e}
          have hsV : sigma 1 (a * e) = (a + 1) * (e + 1) := by
            rw [sigma_mul_prime he (prime_ne_dvd he ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (e + 1) = 12 * (3 * wa * we) := by rw [hwa, hwe]; try ring
          have hu_b : b ∣ 3 * wa * we := by
            have h1 : b ∣ (a + 1) * (e + 1) := hK_b.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2b c6b) h1)
          have hu_c : c ∣ 3 * wa * we := by
            have h1 : c ∣ (a + 1) * (e + 1) := hK_c.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2c c6c) h1)
          have hu_d : d ∣ 3 * wa * we := by
            have h1 : d ∣ (a + 1) * (e + 1) := hK_d.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2d c6d) h1)
          have hprod : ∏ x ∈ ({b, c, d} : Finset ℕ), x = b * c * d := by
            rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), Finset.prod_pair (by omega)]; ring
          have hres := class_merge (E := 1) (V := a * e) (u := 3 * wa * we) (L := 12)
            ({b, c, d} : Finset ℕ) ({1, 2, 3, 4} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            ⟨b, by simp⟩
            (lt_of_le_of_lt Finset.card_le_three (by decide))
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl | rfl <;> omega)
            (Nat.mul_pos ha.pos he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_right ((Nat.coprime_primes hb ha).2 (by omega)) ((Nat.coprime_primes hb he).2 (by omega))) (Nat.Coprime.mul_right ((Nat.coprime_primes hc ha).2 (by omega)) ((Nat.coprime_primes hc he).2 (by omega)))) (Nat.Coprime.mul_right ((Nat.coprime_primes hd ha).2 (by omega)) ((Nat.coprime_primes hd he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha nd_aa nd_ae)) (cop_of_not_dvd he (not_dvd_mul_of he nd_ea nd_ee))))
            (class_mul (class_one ha ha3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ b * c := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 5 * 5 * 5 ≤ b * c * d := Nat.mul_le_mul h1 (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({b, c, d} : Finset ℕ), x) * (a * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
      · -- b stays
        have nd_be : ¬ b ∣ e + 1 := fun h => hK_b (h.trans ⟨1, by ring⟩)
        by_cases hK_a : a ∣ (b + 1) * (e + 1)
        · -- a merged
          -- K = {a, c, d}, V = {b, e}
          have hsV : sigma 1 (b * e) = (b + 1) * (e + 1) := by
            rw [sigma_mul_prime he (prime_ne_dvd he hb (by omega)), sigma_prime' hb]
          have hPi : (b + 1) * (e + 1) = 12 * (3 * wb * we) := by rw [hwb, hwe]; try ring
          have hu_a : a ∣ 3 * wb * we := by
            have h1 : a ∣ (b + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2a c6a) h1)
          have hu_c : c ∣ 3 * wb * we := by
            have h1 : c ∣ (b + 1) * (e + 1) := hK_c.trans ⟨(b + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2c c6c) h1)
          have hu_d : d ∣ 3 * wb * we := by
            have h1 : d ∣ (b + 1) * (e + 1) := hK_d.trans ⟨(b + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2d c6d) h1)
          have hprod : ∏ x ∈ ({a, c, d} : Finset ℕ), x = a * c * d := by
            rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), Finset.prod_pair (by omega)]; ring
          have hres := class_merge (E := 1) (V := b * e) (u := 3 * wb * we) (L := 12)
            ({a, c, d} : Finset ℕ) ({1, 2, 3, 4} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            ⟨a, by simp⟩
            (lt_of_le_of_lt Finset.card_le_three (by decide))
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl | rfl <;> omega)
            (Nat.mul_pos hb.pos he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_right ((Nat.coprime_primes ha hb).2 (by omega)) ((Nat.coprime_primes ha he).2 (by omega))) (Nat.Coprime.mul_right ((Nat.coprime_primes hc hb).2 (by omega)) ((Nat.coprime_primes hc he).2 (by omega)))) (Nat.Coprime.mul_right ((Nat.coprime_primes hd hb).2 (by omega)) ((Nat.coprime_primes hd he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (cop_of_not_dvd hb (not_dvd_mul_of hb nd_bb nd_be)) (cop_of_not_dvd he (not_dvd_mul_of he nd_eb nd_ee))))
            (class_mul (class_one hb hb3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ a * c := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 5 * 5 * 5 ≤ a * c * d := Nat.mul_le_mul h1 (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a, c, d} : Finset ℕ), x) * (b * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ab : ¬ a ∣ b + 1 := fun h => hK_a (h.trans ⟨(e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(b + 1), by ring⟩)
          -- K = {c, d}, V = {a, b, e}
          have hsV : sigma 1 (a * b * e) = (a + 1) * (b + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hb (by omega))), sigma_mul_prime hb (prime_ne_dvd hb ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (b + 1) * (e + 1) = 6 * (wa * ((b + 1) * (e + 1))) := by rw [hwa]; try ring
          have hu_c : c ∣ wa * ((b + 1) * (e + 1)) := by
            have h1 : c ∣ (a + 1) * (b + 1) * (e + 1) := hK_c.trans ⟨(a + 1) * (b + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6c h1)
          have hu_d : d ∣ wa * ((b + 1) * (e + 1)) := by
            have h1 : d ∣ (a + 1) * (b + 1) * (e + 1) := hK_d.trans ⟨(a + 1) * (b + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6d h1)
          have hprod : ∏ x ∈ ({c, d} : Finset ℕ), x = c * d := Finset.prod_pair (by omega)
          have hres := class_merge (E := 1) (V := a * b * e) (u := wa * ((b + 1) * (e + 1))) (L := 6)
            ({c, d} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            ⟨c, by simp⟩
            (by rw [Finset.card_pair (by omega)]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hc ha).2 (by omega)) ((Nat.coprime_primes hc hb).2 (by omega))) ((Nat.coprime_primes hc he).2 (by omega))) (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hd ha).2 (by omega)) ((Nat.coprime_primes hd hb).2 (by omega))) ((Nat.coprime_primes hd he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ab) nd_ae)) (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_ba nd_bb) nd_be))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_eb) nd_ee))))
            (class_mul (class_mul (class_one ha ha3) hb hb3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ c * d := Nat.mul_le_mul (by omega) (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({c, d} : Finset ℕ), x) * (a * b * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
    · -- c stays
      have nd_ce : ¬ c ∣ e + 1 := fun h => hK_c (h.trans ⟨1, by ring⟩)
      by_cases hK_b : b ∣ (c + 1) * (e + 1)
      · -- b merged
        by_cases hK_a : a ∣ (c + 1) * (e + 1)
        · -- a merged
          -- K = {a, b, d}, V = {c, e}
          have hsV : sigma 1 (c * e) = (c + 1) * (e + 1) := by
            rw [sigma_mul_prime he (prime_ne_dvd he hc (by omega)), sigma_prime' hc]
          have hPi : (c + 1) * (e + 1) = 12 * (3 * wc * we) := by rw [hwc, hwe]; try ring
          have hu_a : a ∣ 3 * wc * we := by
            have h1 : a ∣ (c + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2a c6a) h1)
          have hu_b : b ∣ 3 * wc * we := by
            have h1 : b ∣ (c + 1) * (e + 1) := hK_b.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2b c6b) h1)
          have hu_d : d ∣ 3 * wc * we := by
            have h1 : d ∣ (c + 1) * (e + 1) := hK_d.trans ⟨(c + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2d c6d) h1)
          have hprod : ∏ x ∈ ({a, b, d} : Finset ℕ), x = a * b * d := by
            rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), Finset.prod_pair (by omega)]; ring
          have hres := class_merge (E := 1) (V := c * e) (u := 3 * wc * we) (L := 12)
            ({a, b, d} : Finset ℕ) ({1, 2, 3, 4} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            ⟨a, by simp⟩
            (lt_of_le_of_lt Finset.card_le_three (by decide))
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl | rfl <;> omega)
            (Nat.mul_pos hc.pos he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_right ((Nat.coprime_primes ha hc).2 (by omega)) ((Nat.coprime_primes ha he).2 (by omega))) (Nat.Coprime.mul_right ((Nat.coprime_primes hb hc).2 (by omega)) ((Nat.coprime_primes hb he).2 (by omega)))) (Nat.Coprime.mul_right ((Nat.coprime_primes hd hc).2 (by omega)) ((Nat.coprime_primes hd he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (cop_of_not_dvd hc (not_dvd_mul_of hc nd_cc nd_ce)) (cop_of_not_dvd he (not_dvd_mul_of he nd_ec nd_ee))))
            (class_mul (class_one hc hc3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 5 * 5 * 5 ≤ a * b * d := Nat.mul_le_mul h1 (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a, b, d} : Finset ℕ), x) * (c * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ac : ¬ a ∣ c + 1 := fun h => hK_a (h.trans ⟨(e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(c + 1), by ring⟩)
          -- K = {b, d}, V = {a, c, e}
          have hsV : sigma 1 (a * c * e) = (a + 1) * (c + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hc (by omega))), sigma_mul_prime hc (prime_ne_dvd hc ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (c + 1) * (e + 1) = 6 * (wa * ((c + 1) * (e + 1))) := by rw [hwa]; try ring
          have hu_b : b ∣ wa * ((c + 1) * (e + 1)) := by
            have h1 : b ∣ (a + 1) * (c + 1) * (e + 1) := hK_b.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6b h1)
          have hu_d : d ∣ wa * ((c + 1) * (e + 1)) := by
            have h1 : d ∣ (a + 1) * (c + 1) * (e + 1) := hK_d.trans ⟨(a + 1) * (c + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6d h1)
          have hprod : ∏ x ∈ ({b, d} : Finset ℕ), x = b * d := Finset.prod_pair (by omega)
          have hres := class_merge (E := 1) (V := a * c * e) (u := wa * ((c + 1) * (e + 1))) (L := 6)
            ({b, d} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            ⟨b, by simp⟩
            (by rw [Finset.card_pair (by omega)]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos ha.pos hc.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hb ha).2 (by omega)) ((Nat.coprime_primes hb hc).2 (by omega))) ((Nat.coprime_primes hb he).2 (by omega))) (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hd ha).2 (by omega)) ((Nat.coprime_primes hd hc).2 (by omega))) ((Nat.coprime_primes hd he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ac) nd_ae)) (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_ca nd_cc) nd_ce))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_ec) nd_ee))))
            (class_mul (class_mul (class_one ha ha3) hc hc3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ b * d := Nat.mul_le_mul (by omega) (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({b, d} : Finset ℕ), x) * (a * c * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
      · -- b stays
        have nd_bc : ¬ b ∣ c + 1 := fun h => hK_b (h.trans ⟨(e + 1), by ring⟩)
        have nd_be : ¬ b ∣ e + 1 := fun h => hK_b (h.trans ⟨(c + 1), by ring⟩)
        by_cases hK_a : a ∣ (b + 1) * (c + 1) * (e + 1)
        · -- a merged
          -- K = {a, d}, V = {b, c, e}
          have hsV : sigma 1 (b * c * e) = (b + 1) * (c + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (prime_ne_dvd he hb (by omega)) (prime_ne_dvd he hc (by omega))), sigma_mul_prime hc (prime_ne_dvd hc hb (by omega)), sigma_prime' hb]
          have hPi : (b + 1) * (c + 1) * (e + 1) = 6 * (wb * ((c + 1) * (e + 1))) := by rw [hwb]; try ring
          have hu_a : a ∣ wb * ((c + 1) * (e + 1)) := by
            have h1 : a ∣ (b + 1) * (c + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6a h1)
          have hu_d : d ∣ wb * ((c + 1) * (e + 1)) := by
            have h1 : d ∣ (b + 1) * (c + 1) * (e + 1) := hK_d.trans ⟨(b + 1) * (c + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6d h1)
          have hprod : ∏ x ∈ ({a, d} : Finset ℕ), x = a * d := Finset.prod_pair (by omega)
          have hres := class_merge (E := 1) (V := b * c * e) (u := wb * ((c + 1) * (e + 1))) (L := 6)
            ({a, d} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            ⟨a, by simp⟩
            (by rw [Finset.card_pair (by omega)]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes ha hb).2 (by omega)) ((Nat.coprime_primes ha hc).2 (by omega))) ((Nat.coprime_primes ha he).2 (by omega))) (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hd hb).2 (by omega)) ((Nat.coprime_primes hd hc).2 (by omega))) ((Nat.coprime_primes hd he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_bb nd_bc) nd_be)) (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_cb nd_cc) nd_ce))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he nd_eb nd_ec) nd_ee))))
            (class_mul (class_mul (class_one hb hb3) hc hc3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ a * d := Nat.mul_le_mul (by omega) (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a, d} : Finset ℕ), x) * (b * c * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ab : ¬ a ∣ b + 1 := fun h => hK_a (h.trans ⟨(c + 1) * (e + 1), by ring⟩)
          have nd_ac : ¬ a ∣ c + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (c + 1), by ring⟩)
          -- K = {d}, V = {a, b, c, e}
          have hsV : sigma 1 (a * b * c * e) = (a + 1) * (b + 1) * (c + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hb (by omega))) (prime_ne_dvd he hc (by omega))), sigma_mul_prime hc (not_dvd_mul_of hc (prime_ne_dvd hc ha (by omega)) (prime_ne_dvd hc hb (by omega))), sigma_mul_prime hb (prime_ne_dvd hb ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (b + 1) * (c + 1) * (e + 1) = 2 * (3 * wa * ((b + 1) * (c + 1) * (e + 1))) := by rw [hwa]; try ring
          have hu_d : d ∣ 3 * wa * ((b + 1) * (c + 1) * (e + 1)) := by
            have h1 : d ∣ (a + 1) * (b + 1) * (c + 1) * (e + 1) := hK_d.trans ⟨(a + 1) * (b + 1) * (c + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left k2d h1)
          have hprod : ∏ x ∈ ({d} : Finset ℕ), x = d := Finset.prod_singleton _ _
          have hres := class_merge (E := 1) (V := a * b * c * e) (u := 3 * wa * ((b + 1) * (c + 1) * (e + 1))) (L := 2)
            ({d} : Finset ℕ) ({1, 2} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            ⟨d, by simp⟩
            (by rw [Finset.card_singleton]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hd ha).2 (by omega)) ((Nat.coprime_primes hd hb).2 (by omega))) ((Nat.coprime_primes hd hc).2 (by omega))) ((Nat.coprime_primes hd he).2 (by omega))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ab) nd_ac) nd_ae)) (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_ba nd_bb) nd_bc) nd_be))) (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_ca nd_cb) nd_cc) nd_ce))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_eb) nd_ec) nd_ee))))
            (class_mul (class_mul (class_mul (class_one ha ha3) hb hb3) hc hc3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            (by
              rw [hprod]
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({d} : Finset ℕ), x) * (a * b * c * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
  · -- d stays
    have nd_de : ¬ d ∣ e + 1 := fun h => hK_d (h.trans ⟨1, by ring⟩)
    by_cases hK_c : c ∣ (d + 1) * (e + 1)
    · -- c merged
      by_cases hK_b : b ∣ (d + 1) * (e + 1)
      · -- b merged
        by_cases hK_a : a ∣ (d + 1) * (e + 1)
        · -- a merged
          -- K = {a, b, c}, V = {d, e}
          have hsV : sigma 1 (d * e) = (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (prime_ne_dvd he hd (by omega)), sigma_prime' hd]
          have hPi : (d + 1) * (e + 1) = 12 * (3 * wd * we) := by rw [hwd, hwe]; try ring
          have hu_a : a ∣ 3 * wd * we := by
            have h1 : a ∣ (d + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2a c6a) h1)
          have hu_b : b ∣ 3 * wd * we := by
            have h1 : b ∣ (d + 1) * (e + 1) := hK_b.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2b c6b) h1)
          have hu_c : c ∣ 3 * wd * we := by
            have h1 : c ∣ (d + 1) * (e + 1) := hK_c.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left (by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2c c6c) h1)
          have hprod : ∏ x ∈ ({a, b, c} : Finset ℕ), x = a * b * c := by
            rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), Finset.prod_pair (by omega)]; ring
          have hres := class_merge (E := 1) (V := d * e) (u := 3 * wd * we) (L := 12)
            ({a, b, c} : Finset ℕ) ({1, 2, 3, 4} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            ⟨a, by simp⟩
            (lt_of_le_of_lt Finset.card_le_three (by decide))
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl | rfl <;> omega)
            (Nat.mul_pos hd.pos he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_right ((Nat.coprime_primes ha hd).2 (by omega)) ((Nat.coprime_primes ha he).2 (by omega))) (Nat.Coprime.mul_right ((Nat.coprime_primes hb hd).2 (by omega)) ((Nat.coprime_primes hb he).2 (by omega)))) (Nat.Coprime.mul_right ((Nat.coprime_primes hc hd).2 (by omega)) ((Nat.coprime_primes hc he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (cop_of_not_dvd hd (not_dvd_mul_of hd nd_dd nd_de)) (cop_of_not_dvd he (not_dvd_mul_of he nd_ed nd_ee))))
            (class_mul (class_one hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 5 * 5 * 5 ≤ a * b * c := Nat.mul_le_mul h1 (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a, b, c} : Finset ℕ), x) * (d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ad : ¬ a ∣ d + 1 := fun h => hK_a (h.trans ⟨(e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(d + 1), by ring⟩)
          -- K = {b, c}, V = {a, d, e}
          have hsV : sigma 1 (a * d * e) = (a + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (prime_ne_dvd hd ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (d + 1) * (e + 1) = 6 * (wa * ((d + 1) * (e + 1))) := by rw [hwa]; try ring
          have hu_b : b ∣ wa * ((d + 1) * (e + 1)) := by
            have h1 : b ∣ (a + 1) * (d + 1) * (e + 1) := hK_b.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6b h1)
          have hu_c : c ∣ wa * ((d + 1) * (e + 1)) := by
            have h1 : c ∣ (a + 1) * (d + 1) * (e + 1) := hK_c.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6c h1)
          have hprod : ∏ x ∈ ({b, c} : Finset ℕ), x = b * c := Finset.prod_pair (by omega)
          have hres := class_merge (E := 1) (V := a * d * e) (u := wa * ((d + 1) * (e + 1))) (L := 6)
            ({b, c} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            ⟨b, by simp⟩
            (by rw [Finset.card_pair (by omega)]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos ha.pos hd.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hb ha).2 (by omega)) ((Nat.coprime_primes hb hd).2 (by omega))) ((Nat.coprime_primes hb he).2 (by omega))) (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hc ha).2 (by omega)) ((Nat.coprime_primes hc hd).2 (by omega))) ((Nat.coprime_primes hc he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ad) nd_ae)) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_da nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_ed) nd_ee))))
            (class_mul (class_mul (class_one ha ha3) hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ b * c := Nat.mul_le_mul (by omega) (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({b, c} : Finset ℕ), x) * (a * d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
      · -- b stays
        have nd_bd : ¬ b ∣ d + 1 := fun h => hK_b (h.trans ⟨(e + 1), by ring⟩)
        have nd_be : ¬ b ∣ e + 1 := fun h => hK_b (h.trans ⟨(d + 1), by ring⟩)
        by_cases hK_a : a ∣ (b + 1) * (d + 1) * (e + 1)
        · -- a merged
          -- K = {a, c}, V = {b, d, e}
          have hsV : sigma 1 (b * d * e) = (b + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (prime_ne_dvd he hb (by omega)) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (prime_ne_dvd hd hb (by omega)), sigma_prime' hb]
          have hPi : (b + 1) * (d + 1) * (e + 1) = 6 * (wb * ((d + 1) * (e + 1))) := by rw [hwb]; try ring
          have hu_a : a ∣ wb * ((d + 1) * (e + 1)) := by
            have h1 : a ∣ (b + 1) * (d + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6a h1)
          have hu_c : c ∣ wb * ((d + 1) * (e + 1)) := by
            have h1 : c ∣ (b + 1) * (d + 1) * (e + 1) := hK_c.trans ⟨(b + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6c h1)
          have hprod : ∏ x ∈ ({a, c} : Finset ℕ), x = a * c := Finset.prod_pair (by omega)
          have hres := class_merge (E := 1) (V := b * d * e) (u := wb * ((d + 1) * (e + 1))) (L := 6)
            ({a, c} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            ⟨a, by simp⟩
            (by rw [Finset.card_pair (by omega)]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos hb.pos hd.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes ha hb).2 (by omega)) ((Nat.coprime_primes ha hd).2 (by omega))) ((Nat.coprime_primes ha he).2 (by omega))) (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hc hb).2 (by omega)) ((Nat.coprime_primes hc hd).2 (by omega))) ((Nat.coprime_primes hc he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_bb nd_bd) nd_be)) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_db nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he nd_eb nd_ed) nd_ee))))
            (class_mul (class_mul (class_one hb hb3) hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ a * c := Nat.mul_le_mul (by omega) (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a, c} : Finset ℕ), x) * (b * d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ab : ¬ a ∣ b + 1 := fun h => hK_a (h.trans ⟨(d + 1) * (e + 1), by ring⟩)
          have nd_ad : ¬ a ∣ d + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (d + 1), by ring⟩)
          -- K = {c}, V = {a, b, d, e}
          have hsV : sigma 1 (a * b * d * e) = (a + 1) * (b + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hb (by omega))) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (not_dvd_mul_of hd (prime_ne_dvd hd ha (by omega)) (prime_ne_dvd hd hb (by omega))), sigma_mul_prime hb (prime_ne_dvd hb ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (b + 1) * (d + 1) * (e + 1) = 2 * (3 * wa * ((b + 1) * (d + 1) * (e + 1))) := by rw [hwa]; try ring
          have hu_c : c ∣ 3 * wa * ((b + 1) * (d + 1) * (e + 1)) := by
            have h1 : c ∣ (a + 1) * (b + 1) * (d + 1) * (e + 1) := hK_c.trans ⟨(a + 1) * (b + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left k2c h1)
          have hprod : ∏ x ∈ ({c} : Finset ℕ), x = c := Finset.prod_singleton _ _
          have hres := class_merge (E := 1) (V := a * b * d * e) (u := 3 * wa * ((b + 1) * (d + 1) * (e + 1))) (L := 2)
            ({c} : Finset ℕ) ({1, 2} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            ⟨c, by simp⟩
            (by rw [Finset.card_singleton]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hd.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hc ha).2 (by omega)) ((Nat.coprime_primes hc hb).2 (by omega))) ((Nat.coprime_primes hc hd).2 (by omega))) ((Nat.coprime_primes hc he).2 (by omega))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ab) nd_ad) nd_ae)) (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_ba nd_bb) nd_bd) nd_be))) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_da nd_db) nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_eb) nd_ed) nd_ee))))
            (class_mul (class_mul (class_mul (class_one ha ha3) hb hb3) hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            (by
              rw [hprod]
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({c} : Finset ℕ), x) * (a * b * d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
    · -- c stays
      have nd_cd : ¬ c ∣ d + 1 := fun h => hK_c (h.trans ⟨(e + 1), by ring⟩)
      have nd_ce : ¬ c ∣ e + 1 := fun h => hK_c (h.trans ⟨(d + 1), by ring⟩)
      by_cases hK_b : b ∣ (c + 1) * (d + 1) * (e + 1)
      · -- b merged
        by_cases hK_a : a ∣ (c + 1) * (d + 1) * (e + 1)
        · -- a merged
          -- K = {a, b}, V = {c, d, e}
          have hsV : sigma 1 (c * d * e) = (c + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (prime_ne_dvd he hc (by omega)) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (prime_ne_dvd hd hc (by omega)), sigma_prime' hc]
          have hPi : (c + 1) * (d + 1) * (e + 1) = 6 * (wc * ((d + 1) * (e + 1))) := by rw [hwc]; try ring
          have hu_a : a ∣ wc * ((d + 1) * (e + 1)) := by
            have h1 : a ∣ (c + 1) * (d + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6a h1)
          have hu_b : b ∣ wc * ((d + 1) * (e + 1)) := by
            have h1 : b ∣ (c + 1) * (d + 1) * (e + 1) := hK_b.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left c6b h1)
          have hprod : ∏ x ∈ ({a, b} : Finset ℕ), x = a * b := Finset.prod_pair (by omega)
          have hres := class_merge (E := 1) (V := c * d * e) (u := wc * ((d + 1) * (e + 1))) (L := 6)
            ({a, b} : Finset ℕ) ({1, 2, 3} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            ⟨a, by simp⟩
            (by rw [Finset.card_pair (by omega)]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos hc.pos hd.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes ha hc).2 (by omega)) ((Nat.coprime_primes ha hd).2 (by omega))) ((Nat.coprime_primes ha he).2 (by omega))) (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hb hc).2 (by omega)) ((Nat.coprime_primes hb hd).2 (by omega))) ((Nat.coprime_primes hb he).2 (by omega)))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_cc nd_cd) nd_ce)) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_dc nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he nd_ec nd_ed) nd_ee))))
            (class_mul (class_mul (class_one hc hc3) hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by
              rw [hprod]
              have h1 : 5 * 5 ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a, b} : Finset ℕ), x) * (c * d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ac : ¬ a ∣ c + 1 := fun h => hK_a (h.trans ⟨(d + 1) * (e + 1), by ring⟩)
          have nd_ad : ¬ a ∣ d + 1 := fun h => hK_a (h.trans ⟨(c + 1) * (e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(c + 1) * (d + 1), by ring⟩)
          -- K = {b}, V = {a, c, d, e}
          have hsV : sigma 1 (a * c * d * e) = (a + 1) * (c + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hc (by omega))) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (not_dvd_mul_of hd (prime_ne_dvd hd ha (by omega)) (prime_ne_dvd hd hc (by omega))), sigma_mul_prime hc (prime_ne_dvd hc ha (by omega)), sigma_prime' ha]
          have hPi : (a + 1) * (c + 1) * (d + 1) * (e + 1) = 2 * (3 * wa * ((c + 1) * (d + 1) * (e + 1))) := by rw [hwa]; try ring
          have hu_b : b ∣ 3 * wa * ((c + 1) * (d + 1) * (e + 1)) := by
            have h1 : b ∣ (a + 1) * (c + 1) * (d + 1) * (e + 1) := hK_b.trans ⟨(a + 1), by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left k2b h1)
          have hprod : ∏ x ∈ ({b} : Finset ℕ), x = b := Finset.prod_singleton _ _
          have hres := class_merge (E := 1) (V := a * c * d * e) (u := 3 * wa * ((c + 1) * (d + 1) * (e + 1))) (L := 2)
            ({b} : Finset ℕ) ({1, 2} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            ⟨b, by simp⟩
            (by rw [Finset.card_singleton]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hc.pos) hd.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes hb ha).2 (by omega)) ((Nat.coprime_primes hb hc).2 (by omega))) ((Nat.coprime_primes hb hd).2 (by omega))) ((Nat.coprime_primes hb he).2 (by omega))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ac) nd_ad) nd_ae)) (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_ca nd_cc) nd_cd) nd_ce))) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_da nd_dc) nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_ec) nd_ed) nd_ee))))
            (class_mul (class_mul (class_mul (class_one ha ha3) hc hc3) hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            (by
              rw [hprod]
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({b} : Finset ℕ), x) * (a * c * d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
      · -- b stays
        have nd_bc : ¬ b ∣ c + 1 := fun h => hK_b (h.trans ⟨(d + 1) * (e + 1), by ring⟩)
        have nd_bd : ¬ b ∣ d + 1 := fun h => hK_b (h.trans ⟨(c + 1) * (e + 1), by ring⟩)
        have nd_be : ¬ b ∣ e + 1 := fun h => hK_b (h.trans ⟨(c + 1) * (d + 1), by ring⟩)
        by_cases hK_a : a ∣ (b + 1) * (c + 1) * (d + 1) * (e + 1)
        · -- a merged
          -- K = {a}, V = {b, c, d, e}
          have hsV : sigma 1 (b * c * d * e) = (b + 1) * (c + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (not_dvd_mul_of he (prime_ne_dvd he hb (by omega)) (prime_ne_dvd he hc (by omega))) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (not_dvd_mul_of hd (prime_ne_dvd hd hb (by omega)) (prime_ne_dvd hd hc (by omega))), sigma_mul_prime hc (prime_ne_dvd hc hb (by omega)), sigma_prime' hb]
          have hPi : (b + 1) * (c + 1) * (d + 1) * (e + 1) = 2 * (3 * wb * ((c + 1) * (d + 1) * (e + 1))) := by rw [hwb]; try ring
          have hu_a : a ∣ 3 * wb * ((c + 1) * (d + 1) * (e + 1)) := by
            have h1 : a ∣ (b + 1) * (c + 1) * (d + 1) * (e + 1) := hK_a.trans ⟨1, by ring⟩
            rw [hPi] at h1
            exact (Nat.Coprime.dvd_of_dvd_mul_left k2a h1)
          have hprod : ∏ x ∈ ({a} : Finset ℕ), x = a := Finset.prod_singleton _ _
          have hres := class_merge (E := 1) (V := b * c * d * e) (u := 3 * wb * ((c + 1) * (d + 1) * (e + 1))) (L := 2)
            ({a} : Finset ℕ) ({1, 2} : Finset ℕ)
            (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            ⟨a, by simp⟩
            (by rw [Finset.card_singleton]; decide)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; rcases hh with rfl | rfl <;> norm_num)
            (by
              intro x hx h hh h' hh' hlt hdvd
              have hxB : 5 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
              have hpos : 0 < h' - h := by omega
              have hle := Nat.le_of_dvd hpos hdvd
              rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) hd.pos) he.pos)
            (by rw [hprod]; exact (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ((Nat.coprime_primes ha hb).2 (by omega)) ((Nat.coprime_primes ha hc).2 (by omega))) ((Nat.coprime_primes ha hd).2 (by omega))) ((Nat.coprime_primes ha he).2 (by omega))))
            (Nat.coprime_one_right _)
            (Nat.coprime_one_right _)
            (by rw [hsV]; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_bb nd_bc) nd_bd) nd_be)) (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_cb nd_cc) nd_cd) nd_ce))) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_db nd_dc) nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he nd_eb nd_ec) nd_ed) nd_ee))))
            (class_mul (class_mul (class_mul (class_one hb hb3) hc hc3) hd hd3) he he3)
            (by rw [hsV, hPi])
            (by
              refine Finset.prod_primes_dvd _ ?_ ?_
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> exact Nat.prime_iff.1 (by assumption)
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl <;> assumption)
            (by
              rw [hprod]
              omega)
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          have heq : 1 * ((∏ x ∈ ({a} : Finset ℕ), x) * (b * c * d * e)) = a * b * c * d * e := by rw [hprod]; ring
          rw [heq] at hm; exact hm
        · -- a stays
          have nd_ab : ¬ a ∣ b + 1 := fun h => hK_a (h.trans ⟨(c + 1) * (d + 1) * (e + 1), by ring⟩)
          have nd_ac : ¬ a ∣ c + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (d + 1) * (e + 1), by ring⟩)
          have nd_ad : ¬ a ∣ d + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (c + 1) * (e + 1), by ring⟩)
          have nd_ae : ¬ a ∣ e + 1 := fun h => hK_a (h.trans ⟨(b + 1) * (c + 1) * (d + 1), by ring⟩)
          -- K = {}, V = {a, b, c, d, e}
          have hsV : sigma 1 (a * b * c * d * e) = (a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) := by
            rw [sigma_mul_prime he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he (prime_ne_dvd he ha (by omega)) (prime_ne_dvd he hb (by omega))) (prime_ne_dvd he hc (by omega))) (prime_ne_dvd he hd (by omega))), sigma_mul_prime hd (not_dvd_mul_of hd (not_dvd_mul_of hd (prime_ne_dvd hd ha (by omega)) (prime_ne_dvd hd hb (by omega))) (prime_ne_dvd hd hc (by omega))), sigma_mul_prime hc (not_dvd_mul_of hc (prime_ne_dvd hc ha (by omega)) (prime_ne_dvd hc hb (by omega))), sigma_mul_prime hb (prime_ne_dvd hb ha (by omega)), sigma_prime' ha]
          have hres := saturated_merge (K := 1) (V := a * b * c * d * e) one_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos) he.pos)
            (by have := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos); have := he.two_le; nlinarith)
            (Nat.coprime_one_left _)
            (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')
            (by
              have h1 : sigma 1 (1 ^ 2) = 1 := by simp
              rw [h1, one_mul, hsV]
              exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha (not_dvd_mul_of ha (not_dvd_mul_of ha nd_aa nd_ab) nd_ac) nd_ad) nd_ae)) (cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb (not_dvd_mul_of hb (not_dvd_mul_of hb nd_ba nd_bb) nd_bc) nd_bd) nd_be))) (cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc (not_dvd_mul_of hc (not_dvd_mul_of hc nd_ca nd_cb) nd_cc) nd_cd) nd_ce))) (cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd (not_dvd_mul_of hd (not_dvd_mul_of hd nd_da nd_db) nd_dc) nd_dd) nd_de))) (cop_of_not_dvd he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he (not_dvd_mul_of he nd_ea nd_eb) nd_ec) nd_ed) nd_ee))))
          obtain ⟨m, hm0, hm⟩ := hres
          refine ⟨m, hm0, ?_⟩
          rw [one_mul] at hm; exact hm

end A248008

#print axioms A248008.five_primes_two_mod_three
