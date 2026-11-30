import ThreeP

/-!
# A248008 for `n = a b c d`, four primes all `≡ 2 (mod 3)`

`four_primes_two_mod_three`: every such `n` has a witness.  Eight cases by the canonical merge
set (decided from the largest prime down).  When three primes divide `d + 1` the smallest is
moved into the free cofactor `E`.
-/

open ArithmeticFunction

namespace A248008

lemma sigma_prime' {x : ℕ} (hx : x.Prime) : sigma 1 x = x + 1 := by
  rw [sigma_one_apply, hx.sum_divisors]

lemma sigma_two_primes {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) :
    sigma 1 (x * y) = (x + 1) * (y + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hx hy).2 hxy),
    sigma_prime' hx, sigma_prime' hy]

lemma sigma_three_primes {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    sigma 1 (x * y * z) = (x + 1) * (y + 1) * (z + 1) := by
  have c1 : Nat.Coprime (x * y) z :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hx hz).2 hxz) ((Nat.coprime_primes hy hz).2 hyz)
  rw [isMultiplicative_sigma.map_mul_of_coprime c1, sigma_two_primes hx hy hxy, sigma_prime' hz]

lemma cop_of_not_dvd {y A : ℕ} (hy : y.Prime) (h : ¬ y ∣ A) : Nat.Coprime y A :=
  (hy.coprime_iff_not_dvd).2 h

lemma not_dvd_mul_of {y A B : ℕ} (hy : y.Prime) (hA : ¬ y ∣ A) (hB : ¬ y ∣ B) : ¬ y ∣ A * B :=
  fun h => ((hy.dvd_mul).1 h).elim hA hB

lemma prime_ne_dvd {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) : ¬ x ∣ y :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hx hy).1 hd)

lemma six_dvd_succ {y : ℕ} (hy : y.Prime) (hy2 : y ≠ 2) (hy3 : y % 3 = 2) :
    ∃ w, y + 1 = 6 * w := by
  obtain ⟨k, hk⟩ := hy.odd_of_ne_two hy2
  exact ⟨(y + 1) / 6, by omega⟩

lemma coprime_six {x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hx3 : x % 3 = 2) : Nat.Coprime x 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  refine Nat.Coprime.mul_right (cop_of_not_dvd hx ?_) (cop_of_not_dvd hx ?_)
  · exact prime_ne_dvd hx Nat.prime_two hx2
  · intro h
    have := (Nat.prime_dvd_prime_iff_eq hx (by norm_num : Nat.Prime 3)).1 h
    omega

lemma eleven_le {b a : ℕ} (hab : a < b) (ha : 5 ≤ a) (hb : b.Prime) (hb2 : b ≠ 2)
    (hb3 : b % 3 = 2) : 11 ≤ b := by
  obtain ⟨k, hk⟩ := hb.odd_of_ne_two hb2
  omega

set_option maxHeartbeats 4000000 in
/-- **Every `n = a b c d`** with `a < b < c < d` primes, all `≡ 2 (mod 3)`, has a witness. -/
theorem four_primes_two_mod_three {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (ha3 : a % 3 = 2) (hb3 : b % 3 = 2) (hc3 : c % 3 = 2) (hd3 : d % 3 = 2)
    (ha2 : a ≠ 2) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ m : ℕ, 0 < m ∧ m + a * b * c * d ∣ sigma 1 (m * (a * b * c * d)) := by
  have hb2 : b ≠ 2 := by have := ha.two_le; omega
  have hc2 : c ≠ 2 := by have := ha.two_le; omega
  have hd2 : d ≠ 2 := by have := ha.two_le; omega
  have ha5 : 5 ≤ a := by
    have := ha.two_le
    by_contra h
    rw [not_le] at h
    interval_cases a <;> omega
  have hb11 := eleven_le hab ha5 hb hb2 hb3
  have hc11 : 11 ≤ c := by omega
  have oa := ha.odd_of_ne_two ha2
  have ob := hb.odd_of_ne_two hb2
  have oc := hc.odd_of_ne_two hc2
  have od := hd.odd_of_ne_two hd2
  have big : ∀ {x y : ℕ}, x < y → Odd x → Odd y → 2 ≤ x → ¬ y ∣ x + 1 := by
    intro x y hxy hx hy hx2 h
    have := Nat.le_of_dvd (by omega) h
    have hyx : y = x + 1 := by omega
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    omega
  have a2 := ha.two_le
  have b2 := hb.two_le
  have c2 := hc.two_le
  have nba : ¬ b ∣ a + 1 := big hab oa ob a2
  have nca : ¬ c ∣ a + 1 := big (lt_trans hab hbc) oa oc a2
  have nda : ¬ d ∣ a + 1 := big (lt_trans hab (lt_trans hbc hcd)) oa od a2
  have ncb : ¬ c ∣ b + 1 := big hbc ob oc b2
  have ndb : ¬ d ∣ b + 1 := big (lt_trans hbc hcd) ob od b2
  have ndc : ¬ d ∣ c + 1 := big hcd oc od c2
  have naa := not_dvd_succ_self ha.two_le
  have nbb := not_dvd_succ_self hb.two_le
  have ncc := not_dvd_succ_self hc.two_le
  have ndd := not_dvd_succ_self hd.two_le
  have eab : a ≠ b := ne_of_lt hab
  have eac : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have ead : a ≠ d := ne_of_lt (lt_trans hab (lt_trans hbc hcd))
  have ebc : b ≠ c := ne_of_lt hbc
  have ebd : b ≠ d := ne_of_lt (lt_trans hbc hcd)
  have ecd : c ≠ d := ne_of_lt hcd
  obtain ⟨wa, hwa⟩ := six_dvd_succ ha ha2 ha3
  obtain ⟨wb, hwb⟩ := six_dvd_succ hb hb2 hb3
  obtain ⟨wc, hwc⟩ := six_dvd_succ hc hc2 hc3
  obtain ⟨wd, hwd⟩ := six_dvd_succ hd hd2 hd3
  have c6a := coprime_six ha ha2 ha3
  have c6b := coprime_six hb hb2 hb3
  have c6c := coprime_six hc hc2 hc3
  -- class membership of products
  have cl2 : ∀ {x y : ℕ}, x.Prime → y.Prime → x % 3 = 2 → y % 3 = 2 →
      ∀ z : ℕ, z.Prime → z ∣ x * y → z % 3 = 2 := by
    intro x y hx hy hx3 hy3 z hz hzd
    rcases (hz.dvd_mul).1 hzd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hz hx).1 h]; exact hx3
    · rw [(Nat.prime_dvd_prime_iff_eq hz hy).1 h]; exact hy3
  have cl3 : ∀ {x y w : ℕ}, x.Prime → y.Prime → w.Prime → x % 3 = 2 → y % 3 = 2 → w % 3 = 2 →
      ∀ z : ℕ, z.Prime → z ∣ x * y * w → z % 3 = 2 := by
    intro x y w hx hy hw hx3 hy3 hw3 z hz hzd
    rcases (hz.dvd_mul).1 hzd with h | h
    · exact cl2 hx hy hx3 hy3 z hz h
    · rw [(Nat.prime_dvd_prime_iff_eq hz hw).1 h]; exact hw3
  by_cases h_cd : c ∣ d + 1
  · by_cases h_bd : b ∣ d + 1
    · have hbcd : b * c ∣ d + 1 :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hb hc).2 ebc) h_bd h_cd
      by_cases h_ad : a ∣ d + 1
      · -- L1: E = a, K = {b, c}, V = d
        have hbcu : b * c ∣ wd := by
          rw [hwd] at hbcd
          exact (Nat.Coprime.mul_left c6b c6c).dvd_of_dvd_mul_left hbcd
        have := two_merged_class (E := a) (p := b) (q := c) (V := d) (u := wd) hb hc hb3 hc3
          hb2 hc2 ebc ha.pos hd.pos (prime_ne_dvd hb hd ebd) (prime_ne_dvd hc hd ecd)
          (Nat.Coprime.mul_left ((Nat.coprime_primes hb ha).2 (Ne.symm eab))
            ((Nat.coprime_primes hc ha).2 (Ne.symm eac)))
          ((Nat.coprime_primes hd ha).2 (Ne.symm ead))
          (by rw [sigma_prime' hd]; exact cop_of_not_dvd hd ndd)
          (by
            intro z hz hzd
            rw [(Nat.prime_dvd_prime_iff_eq hz hd).1 hzd]; exact hd3)
          (by rw [sigma_prime' hd, hwd]) hbcu (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : a * (b * c * d) = a * b * c * d := by ring
        rw [e] at hm; exact hm
      · -- L2: K = {b, c}, V = a d
        have hsV : sigma 1 (a * d) = 6 * (wa * (d + 1)) := by
          rw [sigma_two_primes ha hd ead, hwa]; ring
        have := two_merged_class (E := 1) (p := b) (q := c) (V := a * d) (u := wa * (d + 1))
          hb hc hb3 hc3 hb2 hc2 ebc one_pos (Nat.mul_pos ha.pos hd.pos)
          (not_dvd_mul_of hb (prime_ne_dvd hb ha (Ne.symm eab)) (prime_ne_dvd hb hd ebd))
          (not_dvd_mul_of hc (prime_ne_dvd hc ha (Ne.symm eac)) (prime_ne_dvd hc hd ecd))
          (Nat.coprime_one_right _) (Nat.coprime_one_right _)
          (by
            rw [sigma_two_primes ha hd ead]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha naa h_ad)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd nda ndd))
          (cl2 ha hd ha3 hd3) hsV (Dvd.dvd.mul_left hbcd _) (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 1 * (b * c * (a * d)) = a * b * c * d := by ring
        rw [e] at hm; exact hm
    · by_cases h_a : a ∣ (b + 1) * (d + 1)
      · -- L3: K = {a, c}, V = b d
        have hsV : sigma 1 (b * d) = 6 * (wb * (d + 1)) := by
          rw [sigma_two_primes hb hd ebd, hwb]; ring
        have hau : a ∣ wb * (d + 1) := by
          have h6 : a ∣ 6 * (wb * (d + 1)) := by
            have e : 6 * (wb * (d + 1)) = (b + 1) * (d + 1) := by rw [hwb]; ring
            rw [e]; exact h_a
          exact c6a.dvd_of_dvd_mul_left h6
        have hcu : c ∣ wb * (d + 1) := Dvd.dvd.mul_left h_cd _
        have hacu : a * c ∣ wb * (d + 1) :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes ha hc).2 eac) hau hcu
        have := two_merged_class (E := 1) (p := a) (q := c) (V := b * d) (u := wb * (d + 1))
          ha hc ha3 hc3 ha2 hc2 eac one_pos (Nat.mul_pos hb.pos hd.pos)
          (not_dvd_mul_of ha (prime_ne_dvd ha hb eab) (prime_ne_dvd ha hd ead))
          (not_dvd_mul_of hc (prime_ne_dvd hc hb (Ne.symm ebc)) (prime_ne_dvd hc hd ecd))
          (Nat.coprime_one_right _) (Nat.coprime_one_right _)
          (by
            rw [sigma_two_primes hb hd ebd]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb nbb h_bd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd ndb ndd))
          (cl2 hb hd hb3 hd3) hsV hacu (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 1 * (a * c * (b * d)) = a * b * c * d := by ring
        rw [e] at hm; exact hm
      · -- L4: K = {c}, V = a b d
        have hna_b : ¬ a ∣ b + 1 := fun h => h_a (Dvd.dvd.mul_right h _)
        have hna_d : ¬ a ∣ d + 1 := fun h => h_a (Dvd.dvd.mul_left h _)
        have hsV := sigma_three_primes ha hb hd eab ead ebd
        have := merge_one_class (E := 1) (x := c) (V := a * b * d) hc hc2 one_pos
          (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hd.pos) (by omega)
          (not_dvd_mul_of hc (not_dvd_mul_of hc (prime_ne_dvd hc ha (Ne.symm eac))
            (prime_ne_dvd hc hb (Ne.symm ebc))) (prime_ne_dvd hc hd ecd))
          (Nat.coprime_one_right _)
          (by rw [hsV]; exact Dvd.dvd.mul_left h_cd _)
          (by rw [hsV, hwa]; exact ⟨3 * wa * (b + 1) * (d + 1), by ring⟩)
          (by
            rw [hsV]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha naa hna_b) hna_d)
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nba nbb) h_bd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nda ndb) ndd))
          (cl3 ha hb hd ha3 hb3 hd3)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 1 * c * (a * b * d) = a * b * c * d := by ring
        rw [e] at hm; exact hm
  · by_cases h_b : b ∣ (c + 1) * (d + 1)
    · by_cases h_a : a ∣ (c + 1) * (d + 1)
      · -- L5: K = {a, b}, V = c d
        have hsV : sigma 1 (c * d) = 6 * (wc * (d + 1)) := by
          rw [sigma_two_primes hc hd ecd, hwc]; ring
        have e6 : 6 * (wc * (d + 1)) = (c + 1) * (d + 1) := by rw [hwc]; ring
        have hau : a ∣ wc * (d + 1) := c6a.dvd_of_dvd_mul_left (by rw [e6]; exact h_a)
        have hbu : b ∣ wc * (d + 1) := c6b.dvd_of_dvd_mul_left (by rw [e6]; exact h_b)
        have habu : a * b ∣ wc * (d + 1) :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes ha hb).2 eab) hau hbu
        have := two_merged_class (E := 1) (p := a) (q := b) (V := c * d) (u := wc * (d + 1))
          ha hb ha3 hb3 ha2 hb2 eab one_pos (Nat.mul_pos hc.pos hd.pos)
          (not_dvd_mul_of ha (prime_ne_dvd ha hc eac) (prime_ne_dvd ha hd ead))
          (not_dvd_mul_of hb (prime_ne_dvd hb hc ebc) (prime_ne_dvd hb hd ebd))
          (Nat.coprime_one_right _) (Nat.coprime_one_right _)
          (by
            rw [sigma_two_primes hc hd ecd]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc ncc h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd ndc ndd))
          (cl2 hc hd hc3 hd3) hsV habu (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 1 * (a * b * (c * d)) = a * b * c * d := by ring
        rw [e] at hm; exact hm
      · -- L6: K = {b}, V = a c d
        have hna_c : ¬ a ∣ c + 1 := fun h => h_a (Dvd.dvd.mul_right h _)
        have hna_d : ¬ a ∣ d + 1 := fun h => h_a (Dvd.dvd.mul_left h _)
        have hsV := sigma_three_primes ha hc hd eac ead ecd
        have := merge_one_class (E := 1) (x := b) (V := a * c * d) hb hb2 one_pos
          (Nat.mul_pos (Nat.mul_pos ha.pos hc.pos) hd.pos) (by omega)
          (not_dvd_mul_of hb (not_dvd_mul_of hb (prime_ne_dvd hb ha (Ne.symm eab))
            (prime_ne_dvd hb hc ebc)) (prime_ne_dvd hb hd ebd))
          (Nat.coprime_one_right _)
          (by
            rw [hsV, mul_assoc]; exact Dvd.dvd.mul_left h_b _)
          (by rw [hsV, hwa]; exact ⟨3 * wa * (c + 1) * (d + 1), by ring⟩)
          (by
            rw [hsV]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha naa hna_c) hna_d)
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc nca ncc) h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nda ndc) ndd))
          (cl3 ha hc hd ha3 hc3 hd3)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 1 * b * (a * c * d) = a * b * c * d := by ring
        rw [e] at hm; exact hm
    · have hnb_c : ¬ b ∣ c + 1 := fun h => h_b (Dvd.dvd.mul_right h _)
      have hnb_d : ¬ b ∣ d + 1 := fun h => h_b (Dvd.dvd.mul_left h _)
      by_cases h_a : a ∣ (b + 1) * (c + 1) * (d + 1)
      · -- L7: K = {a}, V = b c d
        have hsV := sigma_three_primes hb hc hd ebc ebd ecd
        have := merge_one_class (E := 1) (x := a) (V := b * c * d) ha ha2 one_pos
          (Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) hd.pos) (by omega)
          (not_dvd_mul_of ha (not_dvd_mul_of ha (prime_ne_dvd ha hb eab)
            (prime_ne_dvd ha hc eac)) (prime_ne_dvd ha hd ead))
          (Nat.coprime_one_right _)
          (by rw [hsV]; exact h_a)
          (by rw [hsV, hwb]; exact ⟨3 * wb * (c + 1) * (d + 1), by ring⟩)
          (by
            rw [hsV]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nbb hnb_c) hnb_d)
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc ncb ncc) h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd ndb ndc) ndd))
          (cl3 hb hc hd hb3 hc3 hd3)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 1 * a * (b * c * d) = a * b * c * d := by ring
        rw [e] at hm; exact hm
      · -- L8: no collision: m = σ(n) - n
        have hna_b : ¬ a ∣ b + 1 := fun h => h_a (Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _)
        have hna_c : ¬ a ∣ c + 1 := fun h => h_a (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _)
        have hna_d : ¬ a ∣ d + 1 := fun h => h_a (Dvd.dvd.mul_left h _)
        have cabc_d : Nat.Coprime (a * b * c) d :=
          Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes ha hd).2 ead)
            ((Nat.coprime_primes hb hd).2 ebd)) ((Nat.coprime_primes hc hd).2 ecd)
        have hs : sigma 1 (a * b * c * d) = (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime cabc_d,
            sigma_three_primes ha hb hc eab eac ebc, sigma_prime' hd]
        have hres := saturated_merge (K := 1) (V := a * b * c * d) one_pos
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos)
          (by
            have := Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos
            have := hd.two_le
            nlinarith)
          (Nat.coprime_one_left _)
          (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')
          (by
            have h1 : sigma 1 (1 ^ 2) = 1 := by simp
            rw [h1, one_mul, hs]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha
                (not_dvd_mul_of ha naa hna_b) hna_c) hna_d)
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb
                (not_dvd_mul_of hb nba nbb) hnb_c) hnb_d)
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc
                (not_dvd_mul_of hc nca ncb) ncc) h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd
                (not_dvd_mul_of hd nda ndb) ndc) ndd))
        obtain ⟨m, hm0, hm⟩ := hres
        refine ⟨m, hm0, ?_⟩
        rw [one_mul] at hm; exact hm

set_option maxHeartbeats 4000000 in
/-- **Every `n = 2 a b c d`** with `a < b < c < d` primes, all `≡ 2 (mod 3)`, has a witness. -/
theorem two_four_primes_two_mod_three {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (ha3 : a % 3 = 2) (hb3 : b % 3 = 2) (hc3 : c % 3 = 2) (hd3 : d % 3 = 2)
    (ha2 : a ≠ 2) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * (a * b * c * d) ∣ sigma 1 (m * (2 * (a * b * c * d))) := by
  have hb2 : b ≠ 2 := by have := ha.two_le; omega
  have hc2 : c ≠ 2 := by have := ha.two_le; omega
  have hd2 : d ≠ 2 := by have := ha.two_le; omega
  have ha5 : 5 ≤ a := by
    have := ha.two_le
    by_contra h
    rw [not_le] at h
    interval_cases a <;> omega
  have hb11 := eleven_le hab ha5 hb hb2 hb3
  have hc11 : 11 ≤ c := by omega
  have oa := ha.odd_of_ne_two ha2
  have ob := hb.odd_of_ne_two hb2
  have oc := hc.odd_of_ne_two hc2
  have od := hd.odd_of_ne_two hd2
  have big : ∀ {x y : ℕ}, x < y → Odd x → Odd y → 2 ≤ x → ¬ y ∣ x + 1 := by
    intro x y hxy hx hy hx2 h
    have := Nat.le_of_dvd (by omega) h
    have hyx : y = x + 1 := by omega
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    omega
  have a2 := ha.two_le
  have b2 := hb.two_le
  have c2 := hc.two_le
  have nba : ¬ b ∣ a + 1 := big hab oa ob a2
  have nca : ¬ c ∣ a + 1 := big (lt_trans hab hbc) oa oc a2
  have nda : ¬ d ∣ a + 1 := big (lt_trans hab (lt_trans hbc hcd)) oa od a2
  have ncb : ¬ c ∣ b + 1 := big hbc ob oc b2
  have ndb : ¬ d ∣ b + 1 := big (lt_trans hbc hcd) ob od b2
  have ndc : ¬ d ∣ c + 1 := big hcd oc od c2
  have naa := not_dvd_succ_self ha.two_le
  have nbb := not_dvd_succ_self hb.two_le
  have ncc := not_dvd_succ_self hc.two_le
  have ndd := not_dvd_succ_self hd.two_le
  have eab : a ≠ b := ne_of_lt hab
  have eac : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have ead : a ≠ d := ne_of_lt (lt_trans hab (lt_trans hbc hcd))
  have ebc : b ≠ c := ne_of_lt hbc
  have ebd : b ≠ d := ne_of_lt (lt_trans hbc hcd)
  have ecd : c ≠ d := ne_of_lt hcd
  obtain ⟨wa, hwa⟩ := six_dvd_succ ha ha2 ha3
  obtain ⟨wb, hwb⟩ := six_dvd_succ hb hb2 hb3
  obtain ⟨wc, hwc⟩ := six_dvd_succ hc hc2 hc3
  obtain ⟨wd, hwd⟩ := six_dvd_succ hd hd2 hd3
  have c6a := coprime_six ha ha2 ha3
  have c6b := coprime_six hb hb2 hb3
  have c6c := coprime_six hc hc2 hc3
  have k2a : Nat.Coprime a 2 := cop_of_not_dvd ha (prime_ne_dvd ha Nat.prime_two ha2)
  have k2b : Nat.Coprime b 2 := cop_of_not_dvd hb (prime_ne_dvd hb Nat.prime_two hb2)
  have k2c : Nat.Coprime c 2 := cop_of_not_dvd hc (prime_ne_dvd hc Nat.prime_two hc2)
  have k2d : Nat.Coprime d 2 := cop_of_not_dvd hd (prime_ne_dvd hd Nat.prime_two hd2)
  have hc17 : 17 ≤ c := by
    obtain ⟨k, hk⟩ := oc
    omega
  -- class membership of products
  have cl2 : ∀ {x y : ℕ}, x.Prime → y.Prime → x % 3 = 2 → y % 3 = 2 →
      ∀ z : ℕ, z.Prime → z ∣ x * y → z % 3 = 2 := by
    intro x y hx hy hx3 hy3 z hz hzd
    rcases (hz.dvd_mul).1 hzd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hz hx).1 h]; exact hx3
    · rw [(Nat.prime_dvd_prime_iff_eq hz hy).1 h]; exact hy3
  have cl3 : ∀ {x y w : ℕ}, x.Prime → y.Prime → w.Prime → x % 3 = 2 → y % 3 = 2 → w % 3 = 2 →
      ∀ z : ℕ, z.Prime → z ∣ x * y * w → z % 3 = 2 := by
    intro x y w hx hy hw hx3 hy3 hw3 z hz hzd
    rcases (hz.dvd_mul).1 hzd with h | h
    · exact cl2 hx hy hx3 hy3 z hz h
    · rw [(Nat.prime_dvd_prime_iff_eq hz hw).1 h]; exact hw3
  by_cases h_cd : c ∣ d + 1
  · by_cases h_bd : b ∣ d + 1
    · have hbcd : b * c ∣ d + 1 :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hb hc).2 ebc) h_bd h_cd
      by_cases h_ad : a ∣ d + 1
      · -- L1: E = a, K = {b, c}, V = d
        have hbcu : b * c ∣ wd := by
          rw [hwd] at hbcd
          exact (Nat.Coprime.mul_left c6b c6c).dvd_of_dvd_mul_left hbcd
        have := two_merged_class (E := 2 * a) (p := b) (q := c) (V := d) (u := wd) hb hc hb3 hc3
          hb2 hc2 ebc (by have := ha.pos; omega) hd.pos (prime_ne_dvd hb hd ebd)
          (prime_ne_dvd hc hd ecd)
          (Nat.Coprime.mul_left
            (Nat.Coprime.mul_right k2b ((Nat.coprime_primes hb ha).2 (Ne.symm eab)))
            (Nat.Coprime.mul_right k2c ((Nat.coprime_primes hc ha).2 (Ne.symm eac))))
          (Nat.Coprime.mul_right k2d ((Nat.coprime_primes hd ha).2 (Ne.symm ead)))
          (by rw [sigma_prime' hd]; exact cop_of_not_dvd hd ndd)
          (by
            intro z hz hzd
            rw [(Nat.prime_dvd_prime_iff_eq hz hd).1 hzd]; exact hd3)
          (by rw [sigma_prime' hd, hwd]) hbcu (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * a * (b * c * d) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
      · -- L2: K = {b, c}, V = a d
        have hsV : sigma 1 (a * d) = 6 * (wa * (d + 1)) := by
          rw [sigma_two_primes ha hd ead, hwa]; ring
        have := two_merged_class (E := 2) (p := b) (q := c) (V := a * d) (u := wa * (d + 1))
          hb hc hb3 hc3 hb2 hc2 ebc (by norm_num) (Nat.mul_pos ha.pos hd.pos)
          (not_dvd_mul_of hb (prime_ne_dvd hb ha (Ne.symm eab)) (prime_ne_dvd hb hd ebd))
          (not_dvd_mul_of hc (prime_ne_dvd hc ha (Ne.symm eac)) (prime_ne_dvd hc hd ecd))
          (Nat.Coprime.mul_left k2b k2c) (Nat.Coprime.mul_left k2a k2d)
          (by
            rw [sigma_two_primes ha hd ead]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha naa h_ad)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd nda ndd))
          (cl2 ha hd ha3 hd3) hsV (Dvd.dvd.mul_left hbcd _) (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * (b * c * (a * d)) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
    · by_cases h_a : a ∣ (b + 1) * (d + 1)
      · -- L3: K = {a, c}, V = b d
        have hsV : sigma 1 (b * d) = 6 * (wb * (d + 1)) := by
          rw [sigma_two_primes hb hd ebd, hwb]; ring
        have hau : a ∣ wb * (d + 1) := by
          have h6 : a ∣ 6 * (wb * (d + 1)) := by
            have e : 6 * (wb * (d + 1)) = (b + 1) * (d + 1) := by rw [hwb]; ring
            rw [e]; exact h_a
          exact c6a.dvd_of_dvd_mul_left h6
        have hcu : c ∣ wb * (d + 1) := Dvd.dvd.mul_left h_cd _
        have hacu : a * c ∣ wb * (d + 1) :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes ha hc).2 eac) hau hcu
        have := two_merged_class (E := 2) (p := a) (q := c) (V := b * d) (u := wb * (d + 1))
          ha hc ha3 hc3 ha2 hc2 eac (by norm_num) (Nat.mul_pos hb.pos hd.pos)
          (not_dvd_mul_of ha (prime_ne_dvd ha hb eab) (prime_ne_dvd ha hd ead))
          (not_dvd_mul_of hc (prime_ne_dvd hc hb (Ne.symm ebc)) (prime_ne_dvd hc hd ecd))
          (Nat.Coprime.mul_left k2a k2c) (Nat.Coprime.mul_left k2b k2d)
          (by
            rw [sigma_two_primes hb hd ebd]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb nbb h_bd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd ndb ndd))
          (cl2 hb hd hb3 hd3) hsV hacu (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * (a * c * (b * d)) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
      · -- L4: K = {c}, V = a b d
        have hna_b : ¬ a ∣ b + 1 := fun h => h_a (Dvd.dvd.mul_right h _)
        have hna_d : ¬ a ∣ d + 1 := fun h => h_a (Dvd.dvd.mul_left h _)
        have hsV := sigma_three_primes ha hb hd eab ead ebd
        have := merge_one_class (E := 2) (x := c) (V := a * b * d) hc hc2 (by norm_num)
          (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hd.pos) (by omega)
          (not_dvd_mul_of hc (not_dvd_mul_of hc (prime_ne_dvd hc ha (Ne.symm eac))
            (prime_ne_dvd hc hb (Ne.symm ebc))) (prime_ne_dvd hc hd ecd))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left k2a k2b) k2d)
          (by rw [hsV]; exact Dvd.dvd.mul_left h_cd _)
          (by rw [hsV, hwa]; exact ⟨3 * wa * (b + 1) * (d + 1), by ring⟩)
          (by
            rw [hsV]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha naa hna_b) hna_d)
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nba nbb) h_bd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nda ndb) ndd))
          (cl3 ha hb hd ha3 hb3 hd3)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * c * (a * b * d) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
  · by_cases h_b : b ∣ (c + 1) * (d + 1)
    · by_cases h_a : a ∣ (c + 1) * (d + 1)
      · -- L5: K = {a, b}, V = c d
        have hsV : sigma 1 (c * d) = 6 * (wc * (d + 1)) := by
          rw [sigma_two_primes hc hd ecd, hwc]; ring
        have e6 : 6 * (wc * (d + 1)) = (c + 1) * (d + 1) := by rw [hwc]; ring
        have hau : a ∣ wc * (d + 1) := c6a.dvd_of_dvd_mul_left (by rw [e6]; exact h_a)
        have hbu : b ∣ wc * (d + 1) := c6b.dvd_of_dvd_mul_left (by rw [e6]; exact h_b)
        have habu : a * b ∣ wc * (d + 1) :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes ha hb).2 eab) hau hbu
        have := two_merged_class (E := 2) (p := a) (q := b) (V := c * d) (u := wc * (d + 1))
          ha hb ha3 hb3 ha2 hb2 eab (by norm_num) (Nat.mul_pos hc.pos hd.pos)
          (not_dvd_mul_of ha (prime_ne_dvd ha hc eac) (prime_ne_dvd ha hd ead))
          (not_dvd_mul_of hb (prime_ne_dvd hb hc ebc) (prime_ne_dvd hb hd ebd))
          (Nat.Coprime.mul_left k2a k2b) (Nat.Coprime.mul_left k2c k2d)
          (by
            rw [sigma_two_primes hc hd ecd]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc ncc h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd ndc ndd))
          (cl2 hc hd hc3 hd3) hsV habu (by nlinarith)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * (a * b * (c * d)) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
      · -- L6: K = {b}, V = a c d
        have hna_c : ¬ a ∣ c + 1 := fun h => h_a (Dvd.dvd.mul_right h _)
        have hna_d : ¬ a ∣ d + 1 := fun h => h_a (Dvd.dvd.mul_left h _)
        have hsV := sigma_three_primes ha hc hd eac ead ecd
        have := merge_one_class (E := 2) (x := b) (V := a * c * d) hb hb2 (by norm_num)
          (Nat.mul_pos (Nat.mul_pos ha.pos hc.pos) hd.pos) (by omega)
          (not_dvd_mul_of hb (not_dvd_mul_of hb (prime_ne_dvd hb ha (Ne.symm eab))
            (prime_ne_dvd hb hc ebc)) (prime_ne_dvd hb hd ebd))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left k2a k2c) k2d)
          (by
            rw [hsV, mul_assoc]; exact Dvd.dvd.mul_left h_b _)
          (by rw [hsV, hwa]; exact ⟨3 * wa * (c + 1) * (d + 1), by ring⟩)
          (by
            rw [hsV]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop_of_not_dvd ha (not_dvd_mul_of ha (not_dvd_mul_of ha naa hna_c) hna_d)
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc nca ncc) h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd nda ndc) ndd))
          (cl3 ha hc hd ha3 hc3 hd3)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * b * (a * c * d) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
    · have hnb_c : ¬ b ∣ c + 1 := fun h => h_b (Dvd.dvd.mul_right h _)
      have hnb_d : ¬ b ∣ d + 1 := fun h => h_b (Dvd.dvd.mul_left h _)
      by_cases h_a : a ∣ (b + 1) * (c + 1) * (d + 1)
      · -- L7: K = {a}, V = b c d
        have hsV := sigma_three_primes hb hc hd ebc ebd ecd
        have := merge_one_class (E := 2) (x := a) (V := b * c * d) ha ha2 (by norm_num)
          (Nat.mul_pos (Nat.mul_pos hb.pos hc.pos) hd.pos) (by omega)
          (not_dvd_mul_of ha (not_dvd_mul_of ha (prime_ne_dvd ha hb eab)
            (prime_ne_dvd ha hc eac)) (prime_ne_dvd ha hd ead))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left k2b k2c) k2d)
          (by rw [hsV]; exact h_a)
          (by rw [hsV, hwb]; exact ⟨3 * wb * (c + 1) * (d + 1), by ring⟩)
          (by
            rw [hsV]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop_of_not_dvd hb (not_dvd_mul_of hb (not_dvd_mul_of hb nbb hnb_c) hnb_d)
            · exact cop_of_not_dvd hc (not_dvd_mul_of hc (not_dvd_mul_of hc ncb ncc) h_cd)
            · exact cop_of_not_dvd hd (not_dvd_mul_of hd (not_dvd_mul_of hd ndb ndc) ndd))
          (cl3 hb hc hd hb3 hc3 hd3)
        obtain ⟨m, hm0, hm⟩ := this
        refine ⟨m, hm0, ?_⟩
        have e : 2 * a * (b * c * d) = 2 * (a * b * c * d) := by ring
        rw [e] at hm; exact hm
      · -- L8: no collision: m = σ(n) - n
        have hna_b : ¬ a ∣ b + 1 := fun h => h_a (Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _)
        have hna_c : ¬ a ∣ c + 1 := fun h => h_a (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _)
        have hna_d : ¬ a ∣ d + 1 := fun h => h_a (Dvd.dvd.mul_left h _)
        have cabc_d : Nat.Coprime (a * b * c) d :=
          Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes ha hd).2 ead)
            ((Nat.coprime_primes hb hd).2 ebd)) ((Nat.coprime_primes hc hd).2 ecd)
        have hs : sigma 1 (a * b * c * d) = (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime cabc_d,
            sigma_three_primes ha hb hc eab eac ebc, sigma_prime' hd]
        have hs4 : sigma 1 (2 ^ 2) = 7 := by decide
        have p7 : Nat.Prime 7 := by norm_num
        have n7 : ∀ {x : ℕ}, x.Prime → x % 3 = 2 → ¬ x ∣ 7 := by
          intro x hx hx3 h
          have := (Nat.prime_dvd_prime_iff_eq hx p7).1 h
          omega
        refine saturated_merge (K := 2) (V := a * b * c * d) (by norm_num)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos)
          (by
            have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos
            omega)
          (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
            k2a.symm k2b.symm) k2c.symm) k2d.symm) ?_ ?_
        · intro x hx hx2
          have : x = 2 := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 hx2
          subst this
          rw [hs4, hs, hwa, hwb]
          exact ⟨7 * (9 * wa * wb * (c + 1) * (d + 1)), by ring⟩
        · rw [hs4, hs]
          refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_
          · exact cop_of_not_dvd ha (not_dvd_mul_of ha (n7 ha ha3) (not_dvd_mul_of ha
              (not_dvd_mul_of ha (not_dvd_mul_of ha naa hna_b) hna_c) hna_d))
          · exact cop_of_not_dvd hb (not_dvd_mul_of hb (n7 hb hb3) (not_dvd_mul_of hb
              (not_dvd_mul_of hb (not_dvd_mul_of hb nba nbb) hnb_c) hnb_d))
          · exact cop_of_not_dvd hc (not_dvd_mul_of hc (n7 hc hc3) (not_dvd_mul_of hc
              (not_dvd_mul_of hc (not_dvd_mul_of hc nca ncb) ncc) h_cd))
          · exact cop_of_not_dvd hd (not_dvd_mul_of hd (n7 hd hd3) (not_dvd_mul_of hd
              (not_dvd_mul_of hd (not_dvd_mul_of hd nda ndb) ndc) ndd))

end A248008

#print axioms A248008.four_primes_two_mod_three
#print axioms A248008.two_four_primes_two_mod_three
