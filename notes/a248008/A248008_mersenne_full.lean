import MersenneAll

/-!
# A248008 for every `n = 2^a p` (`p` prime), with no exceptional class

`MersenneAll.two_pow_mul_prime_complete` left one class open: `p = 2^(2a+1) - 1` with
`a ≡ 2666 (mod 2667)`.  Here the whole class `a ≡ 2 (mod 3)` of the Mersenne family
`n = 2^a M`, `M = 2^(2a+1) - 1` prime, is settled by three explicit witnesses
(write `X = 2^(2a+1)`, so `M = X - 1` and `σ(M) = X`):

* I.   `a` odd, `5 ∤ a`:  `m = 2^(a+3) · 5 · w`, `5 w = 71 · 4^(a-1) - 1`.
       Then `m + n = 2^a · 9 · (2^(2a+4) - 1)`, `5 ∥ 5w`, `σ(5) = 6`, and `w ≡ 2 (mod 3)`.
* II.  `a` odd, `5 ∣ a`:  `m = 2^(a+1) · (4^a + 1)/5`.
       Then `m + n = 2^a · 3 · (2^(2a+2) - 1)/5`.  With `y = 4^(a/5)`,
       `(4^a + 1)/5 = (y + 1) · (y^4 - y^3 + y^2 - y + 1)/5`, the two factors are coprime and
       `y + 1 ≡ 2 (mod 3)`, so `3 ∣ σ(y + 1) ∣ σ((4^a + 1)/5)`.
* III. `a` even, `a ≡ 2 (mod 3)`:  `m = 2^(a+1) · 5 · w`, `35 w = 11 · 4^a - 1`.
       Then `m + n = 2^a · 9 · (2^(2a+2) - 1)/7`, `5 ∥ 5w` (because `5 ∤ 2a+1`, as `2a+1` is
       prime), `σ(5) = 6`, and `w ≡ 2 (mod 3)`.

All three are instances of `mersenne_scheme`.  Consequence: `two_pow_mul_prime`,
every `n = 2^a p` with `a ≥ 1` and `p` prime has a witness.
-/

open ArithmeticFunction

namespace A248008

/-! ### Powers of 16 and 4096 -/

lemma sixteen_pow_mod25 (k : ℕ) : 16 ^ k % 25 = 16 ^ (k % 5) % 25 := by
  conv_lhs => rw [← Nat.div_add_mod k 5]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma sixteen_pow_mod25_ne6 {k : ℕ} (h : k % 5 ≠ 2) : 16 ^ k % 25 ≠ 6 := by
  rw [sixteen_pow_mod25]
  have h5 : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize k % 5 = r at *
  interval_cases r <;> first | contradiction | norm_num

lemma pow4096_mod25_ne1 {k : ℕ} (h : k % 5 ≠ 0) : 4096 ^ k % 25 ≠ 1 := by
  have e : (4096 : ℕ) ^ k = 16 ^ (3 * k) := by
    rw [pow_mul]; norm_num
  rw [e, sixteen_pow_mod25]
  have h5 : (3 * k) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h0 : (3 * k) % 5 ≠ 0 := by omega
  generalize (3 * k) % 5 = r at *
  interval_cases r <;> first | contradiction | norm_num

lemma sixteen_pow_form (j : ℕ) : ∃ u, 16 ^ j = 15 * u + 1 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨16 * u + 1, ?_⟩
    rw [pow_succ, hu]; ring

lemma sixteen_pow_succ_form (j : ℕ) : ∃ u, 16 ^ (j + 1) = 30 * u + 16 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨16 * u + 8, ?_⟩
    rw [pow_succ, hu]; ring

lemma pow4096_succ_form (j : ℕ) : ∃ u, 4096 ^ (j + 1) = 210 * u + 106 := by
  induction j with
  | zero => exact ⟨19, by norm_num⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨4096 * u + 2067, ?_⟩
    rw [pow_succ, hu]; ring

lemma sigma_five : sigma 1 5 = 6 := by
  have p5 : Nat.Prime 5 := by norm_num
  rw [sigma_one_apply, p5.sum_divisors]

/-! ### Case I: `a` odd, `5 ∤ a` -/

/-- `a = 2(j+1)+1`, `16^(j+1) = 30u + 16`, `X = 8·16^(j+1) = 240u + 128`, `w = 426u + 227`
(`5w = 71·16^(j+1) - 1`).  `m = 2^(a+3)·5·w`, `m + n = 2^a·9·(8X - 1)`. -/
theorem mersenne_odd_of_not_five_dvd {a : ℕ} (ha : 3 ≤ a) (hodd : a % 2 = 1) (h5 : a % 5 ≠ 0)
    (hM : (2 ^ (2 * a + 1) - 1).Prime) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 * (j + 1) + 1 := ⟨a / 2 - 1, by omega⟩
  obtain ⟨u, hu⟩ := sixteen_pow_succ_form j
  have h25 : 16 ^ (j + 1) % 25 ≠ 6 := sixteen_pow_mod25_ne6 (by omega)
  have hX : 2 ^ (2 * (2 * (j + 1) + 1) + 1) = 8 * 16 ^ (j + 1) := by
    rw [show 2 * (2 * (j + 1) + 1) + 1 = 3 + 4 * (j + 1) by ring, pow_add, pow_mul]; norm_num
  rw [hu] at h25 hX
  have p5 : Nat.Prime 5 := by norm_num
  have hMp := hM
  rw [hX] at hMp
  have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  refine mersenne_scheme (a := 2 * (j + 1) + 1) (e := 3) (R := 5) (w := 426 * u + 227) (τ := 3)
    hM (by norm_num) ?_ ?_ ?_ ?_ (three_dvd_sigma (by omega)) ?_
  · -- 5 is coprime to 2 M
    refine (Nat.Prime.coprime_iff_not_dvd p5).2 ?_
    intro hd
    rcases (Nat.Prime.dvd_mul p5).1 hd with h | h
    · norm_num at h
    · rw [hX] at h
      have := (Nat.prime_dvd_prime_iff_eq p5 hMp).1 h
      omega
  · rw [Nat.odd_iff]; omega
  · -- M ∤ w, since 40 w = 71 M + 63
    rw [hX]
    refine ((Nat.Prime.coprime_iff_not_dvd hMp).2 ?_).symm
    intro hd
    have h40 : 8 * (30 * u + 16) - 1 ∣ 40 * (426 * u + 227) := hd.mul_left 40
    have e : 40 * (426 * u + 227) = 71 * (8 * (30 * u + 16) - 1) + 63 := by omega
    rw [e] at h40
    have h63 : 8 * (30 * u + 16) - 1 ∣ 63 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 h40
    have hle := Nat.le_of_dvd (by norm_num) h63
    omega
  · -- 5 ∤ w
    exact ((Nat.Prime.coprime_iff_not_dvd p5).2 (by omega)).symm
  · -- 40 w + M = 9 (8X - 1), and τ σ(5) = 18
    rw [sigma_five, hX, h8]
    exact Dvd.intro 2 (by omega)

/-! ### Case III: `a` even, `a ≡ 2 (mod 3)` -/

/-- `a = 6(j+1)+2`, `4096^(j+1) = 210u + 106`, `X = 32·4096^(j+1) = 6720u + 3392`,
`w = 1056u + 533` (`35w = 176·4096^(j+1) - 1 = 11·4^a - 1`).  `m = 2^(a+1)·5·w`,
`7 (m + n) = 2^a·9·(2X - 1)`. -/
theorem mersenne_even_two_mod_three {a : ℕ} (ha : 8 ≤ a) (heven : a % 2 = 0) (h3 : a % 3 = 2)
    (hM : (2 ^ (2 * a + 1) - 1).Prime) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 6 * (j + 1) + 2 := ⟨a / 6 - 1, by omega⟩
  obtain ⟨u, hu⟩ := pow4096_succ_form j
  have hX : 2 ^ (2 * (6 * (j + 1) + 2) + 1) = 32 * 4096 ^ (j + 1) := by
    rw [show 2 * (6 * (j + 1) + 2) + 1 = 5 + 12 * (j + 1) by ring, pow_add, pow_mul]; norm_num
  -- 5 ∤ j + 1: otherwise 5 ∣ 2a + 1 = 12 (j+1) + 5 and 31 = 2^5 - 1 divides M
  have hj5 : (j + 1) % 5 ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ : ∃ t, j + 1 = 5 * t := ⟨(j + 1) / 5, by omega⟩
    have e : 2 ^ (2 * (6 * (j + 1) + 2) + 1) = 32 ^ (12 * t + 1) := by
      rw [ht, show 2 * (6 * (5 * t) + 2) + 1 = 5 * (12 * t + 1) by ring, pow_mul]; norm_num
    have h31 : 31 ∣ 2 ^ (2 * (6 * (j + 1) + 2) + 1) - 1 := by
      rw [e]
      have h1 : 32 ^ (12 * t + 1) % 31 = 1 := by rw [Nat.pow_mod]; norm_num
      generalize 32 ^ (12 * t + 1) = P at h1
      omega
    have h := (Nat.prime_dvd_prime_iff_eq (by norm_num) hM).1 h31
    rw [hX, hu] at h
    omega
  have h25 : 4096 ^ (j + 1) % 25 ≠ 1 := pow4096_mod25_ne1 hj5
  rw [hu] at h25 hX
  have p5 : Nat.Prime 5 := by norm_num
  have hMp := hM
  rw [hX] at hMp
  refine mersenne_scheme (a := 6 * (j + 1) + 2) (e := 1) (R := 5) (w := 1056 * u + 533) (τ := 3)
    hM (by norm_num) ?_ ?_ ?_ ?_ (three_dvd_sigma (by omega)) ?_
  · refine (Nat.Prime.coprime_iff_not_dvd p5).2 ?_
    intro hd
    rcases (Nat.Prime.dvd_mul p5).1 hd with h | h
    · norm_num at h
    · rw [hX] at h
      have := (Nat.prime_dvd_prime_iff_eq p5 hMp).1 h
      omega
  · rw [Nat.odd_iff]; omega
  · -- M ∤ w, since 70 w = 11 M + 9
    rw [hX]
    refine ((Nat.Prime.coprime_iff_not_dvd hMp).2 ?_).symm
    intro hd
    have h70 : 32 * (210 * u + 106) - 1 ∣ 70 * (1056 * u + 533) := hd.mul_left 70
    have e : 70 * (1056 * u + 533) = 11 * (32 * (210 * u + 106) - 1) + 9 := by omega
    rw [e] at h70
    have h9 : 32 * (210 * u + 106) - 1 ∣ 9 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 h70
    have hle := Nat.le_of_dvd (by norm_num) h9
    omega
  · exact ((Nat.Prime.coprime_iff_not_dvd p5).2 (by clear hM hX hu hMp hj5; omega)).symm
  · -- 7 (10 w + M) = 9 (2X - 1), and τ σ(5) = 18
    rw [sigma_five, hX, pow_one]
    exact Dvd.intro 14 (by omega)

/-! ### Case II: `a` odd, `5 ∣ a` -/

/-- `a = 10j+5`, `16^j = 15u + 1`, `y = 4^(2j+1) = 60u + 4`, `X = 2 y^5`,
`R = y + 1 = 60u + 5`, `w = (y^4 - y^3 + y^2 - y + 1)/5`, so `10 R w = X + 2`.
`m = 2^(a+1)·R·w`, `5 (m + n) = 2^a·3·(2X - 1)`, and `3 ∣ σ(R)` because `R ≡ 2 (mod 3)`. -/
theorem mersenne_odd_of_five_dvd {a : ℕ} (hodd : a % 2 = 1) (h5 : a % 5 = 0)
    (hM : (2 ^ (2 * a + 1) - 1).Prime) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 10 * j + 5 := ⟨a / 10, by omega⟩
  obtain ⟨u, hu⟩ := sixteen_pow_form j
  have hX : 2 ^ (2 * (10 * j + 5) + 1) = 2 * (60 * u + 4) ^ 5 := by
    have e1 : (60 * u + 4 : ℕ) = 4 * 16 ^ j := by rw [hu]; ring
    have e2 : (2 : ℕ) ^ (2 * (10 * j + 5) + 1) = 2 * (4 * 16 ^ j) ^ 5 := by
      have e3 : (16 : ℕ) ^ j = 2 ^ (4 * j) := by rw [pow_mul]; norm_num
      rw [e3]; ring
    rw [e1, e2]
  have hy : 60 * u + 4 ≤ (60 * u + 4) ^ 5 := Nat.le_self_pow (by norm_num) _
  have key : 10 * ((60 * u + 5) *
      (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41)) =
      2 * (60 * u + 4) ^ 5 + 2 := by ring
  have hid : 5 * (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) +
      2 * (60 * u + 5) =
      (60 * u + 5) * (216000 * u ^ 3 + 36000 * u ^ 2 + 2100 * u + 42) + 5 := by ring
  obtain ⟨s, hs⟩ := three_dvd_sigma (w := 60 * u + 5) (by omega)
  have p5 : Nat.Prime 5 := by norm_num
  have hMp := hM
  rw [hX] at hMp
  refine mersenne_scheme (a := 10 * j + 5) (e := 1) (R := 60 * u + 5)
    (w := 2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) (τ := 1)
    hM (by omega) ?_ ?_ ?_ ?_ (one_dvd _) ?_
  · -- R is odd and R < M
    rw [hX]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.coprime_two_left.2 (by rw [Nat.odd_iff]; omega)).symm
    · refine ((Nat.Prime.coprime_iff_not_dvd hMp).2 ?_).symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · rw [Nat.odd_iff]; omega
  · -- M ∤ w, since 10 R w = M + 3
    rw [hX]
    refine ((Nat.Prime.coprime_iff_not_dvd hMp).2 ?_).symm
    intro hd
    have h1 := (hd.mul_left (60 * u + 5)).mul_left 10
    rw [key] at h1
    have e : 2 * (60 * u + 4) ^ 5 + 2 = (2 * (60 * u + 4) ^ 5 - 1) + 3 := by omega
    rw [e] at h1
    have h3 : 2 * (60 * u + 4) ^ 5 - 1 ∣ 3 := (Nat.dvd_add_right (dvd_refl _)).1 h1
    have hle := Nat.le_of_dvd (by norm_num) h3
    omega
  · -- gcd(w, R) divides 5 by `hid`, and w ≡ 1 (mod 5)
    have hg : Nat.gcd (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41)
        (60 * u + 5) ∣ 5 := by
      have h1 := Nat.gcd_dvd_right
        (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) (60 * u + 5)
      have h2 := Nat.gcd_dvd_left
        (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) (60 * u + 5)
      have h3 := dvd_add (h2.mul_left 5) (h1.mul_left 2)
      rw [hid] at h3
      exact (Nat.dvd_add_right (h1.mul_right _)).1 h3
    rcases (Nat.dvd_prime p5).1 hg with h | h
    · exact h
    · exfalso
      have h2 := Nat.gcd_dvd_left
        (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) (60 * u + 5)
      rw [h] at h2
      omega
  · -- 5 (2 R w + M) = 3 (2X - 1) and σ(R) = 3 s
    rw [hs, pow_one, one_mul, hX]
    have hT : 5 * (2 * (60 * u + 5) *
        (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) +
        (2 * (60 * u + 4) ^ 5 - 1)) = 3 * (2 * (2 * (60 * u + 4) ^ 5) - 1) := by
      have e2 : 2 * (60 * u + 5) *
          (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) =
          2 * ((60 * u + 5) *
          (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41)) := by ring
      rw [e2]
      omega
    refine ⟨5 * s, ?_⟩
    calc 3 * s * (2 * (2 * (60 * u + 4) ^ 5) - 1)
        = s * (3 * (2 * (2 * (60 * u + 4) ^ 5) - 1)) := by ring
      _ = s * (5 * (2 * (60 * u + 5) *
        (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) +
        (2 * (60 * u + 4) ^ 5 - 1))) := by rw [hT]
      _ = (2 * (60 * u + 5) *
        (2592000 * u ^ 4 + 648000 * u ^ 3 + 61200 * u ^ 2 + 2580 * u + 41) +
        (2 * (60 * u + 4) ^ 5 - 1)) * (5 * s) := by ring

/-! ### Assembly -/

/-- The Mersenne family `n = 2^a (2^(2a+1) - 1)` in the whole class `a ≡ 2 (mod 3)`, `a ≥ 8`. -/
theorem mersenne_two_mod_three_all {a : ℕ} (ha : 8 ≤ a) (h3 : a % 3 = 2)
    (hM : (2 ^ (2 * a + 1) - 1).Prime) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · exact mersenne_even_two_mod_three ha h h3 hM
  · by_cases h5 : a % 5 = 0
    · exact mersenne_odd_of_five_dvd h h5 hM
    · exact mersenne_odd_of_not_five_dvd (by omega) h h5 hM

/-- **Every `n = 2^a p`** (`a ≥ 1`, `p` prime) has a witness.  No exceptions. -/
theorem two_pow_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  by_cases hex : p = 2 ^ (2 * a + 1) - 1 ∧ a % 2667 = 2666
  · obtain ⟨rfl, h⟩ := hex
    exact mersenne_two_mod_three_all (by omega) (by omega) hp
  · exact two_pow_mul_prime_complete ha hp (fun h1 h2 => hex ⟨h1, h2⟩)

end A248008

#print axioms A248008.mersenne_two_mod_three_all
#print axioms A248008.two_pow_mul_prime
