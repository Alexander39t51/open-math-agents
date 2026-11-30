import Master

/-!
# A248008: the Mersenne block `n = 2^a · M · q`

`M = 2^(2a+1) - 1` prime is the one obstruction to the unified merge theorem: the saturated
choice for `2` brings in `σ(2^(2a)) = M`, which divides `n`.  The fix is to use *fewer* factors
of `2`: take `D' = 2^(a-1) (q + 1)` (only `a` of the `2a + 2` twos of `σ(M q)`), so that the exact
exponent of `2` in `m` becomes `a + t - 1` with `2^t ∥ q - 1`, and the Mersenne factor becomes
`2^(2a+t) - 1` instead of `M`.
-/

open ArithmeticFunction

namespace A248008

set_option maxHeartbeats 2000000 in
/-- `n = 2^(b+1) · M · q` with `M + 1 = 2^(2b+3)`, `M` and `q` prime, `q = 2^t u + 1` (`u` odd,
`2 ≤ t ≤ 2b + 3`).  If `2^(2b+t+2) - 1` is coprime to `M q` and `M ∤ q + 1`, then
`m = (2^(2b+t+2) - 1) · 2^b (q + 1) - n` is a witness. -/
theorem mersenne_block_prime {b t q u M : ℕ} (hM : M.Prime) (hM1 : M + 1 = 2 ^ (2 * b + 3))
    (hq : q.Prime) (hqu : q = 2 ^ t * u + 1) (hu : Odd u) (ht2 : 2 ≤ t) (ht : t ≤ 2 * b + 3)
    (hqM : q ≠ M) (hMq : ¬ M ∣ q + 1)
    (hT : Nat.Coprime (2 ^ (2 * b + t + 2) - 1) (M * q)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ (b + 1) * (M * q) ∣ sigma 1 (m * (2 ^ (b + 1) * (M * q))) := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
    have hu1 : 1 ≤ u := hu.pos
    nlinarith
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hM2 : M ≠ 2 := by
    rintro rfl
    have : 8 ≤ 2 ^ (2 * b + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * b + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hModd : Odd M := hM.odd_of_ne_two hM2
  have cMq : Nat.Coprime M q := (Nat.coprime_primes hM hq).2 (fun h => hqM h.symm)
  have hsV : sigma 1 (M * q) = (M + 1) * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cMq, sigma_one_apply, sigma_one_apply,
      hM.sum_divisors, hq.sum_divisors]
  have hT' : sigma 1 (2 ^ (b + 1 + (b + t))) = 2 ^ (2 * b + t + 2) - 1 := by
    have h := sigma_prime_pow_pred Nat.prime_two (b + 1 + (b + t))
    have e : b + 1 + (b + t) + 1 = 2 * b + t + 2 := by ring
    rw [e] at h
    have : (2 : ℕ) - 1 = 1 := rfl
    rw [this, mul_one] at h
    omega
  -- powers as atoms
  obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ (2 * b + 3) = 2 ^ t * Y ∧ 1 ≤ Y := ⟨2 ^ (2 * b + 3 - t), by
    rw [← pow_add]; congr 1; omega, Nat.one_le_two_pow⟩
  have hX : 2 ^ (2 * b + 3) = 8 * (2 ^ b * 2 ^ b) := by
    rw [show 2 * b + 3 = 3 + (b + b) by ring, pow_add, pow_add]; norm_num
  have hTpow : 2 ^ (2 * b + t + 2) = 4 * (2 ^ b * 2 ^ b) * 2 ^ t := by
    rw [show 2 * b + t + 2 = 2 + (b + b) + t by ring, pow_add, pow_add, pow_add]; norm_num
  have hc : 2 ^ (b + t) = 2 ^ b * 2 ^ t := pow_add 2 b t
  have hc1 : 2 ^ (b + t + 1) = 2 * (2 ^ b * 2 ^ t) := by rw [pow_succ, hc]; ring
  have hb1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have hP : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hQ : 4 ≤ 2 ^ t := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
  have hu1 : 1 ≤ u := hu.pos
  -- the key identity: D' + n = 2^b 2^t (2 Y q - u)
  have hkey : 2 ^ b * (q + 1) + (2 - 1) * (1 * 2 ^ (b + 1) * (1 * 1) * (M * q))
      + 2 ^ b * 2 ^ t * u = 2 ^ b * 2 ^ t * (2 * (Y * q)) := by
    have hMX : M = 2 ^ t * Y - 1 := by omega
    have h1 : 1 ≤ 2 ^ t * Y := by nlinarith [hY.2]
    rw [hb1, hqu]
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e, hMX]
    zify [h1]
    ring
  have huq : u < 2 * (Y * q) := by
    have h1 : u < q := by rw [hqu]; nlinarith
    have h2 : q ≤ Y * q := Nat.le_mul_of_pos_left q hY.2
    omega
  have hres := exact_merge (E := 1) (l := 2) (a := b + 1) (c := b + t) (k := 1) (t := 1)
    (V := M * q) (D' := 2 ^ b * (q + 1)) Nat.prime_two one_pos (by norm_num) (by norm_num)
    (by
      intro h
      rcases (Nat.prime_two.dvd_mul).1 h with h | h
      · exact hM2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hM).1 h).symm
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h).symm)
    (by simp) (by simp) (by simp)
    (by
      rw [hsV, hM1, hX]
      have h1 : sigma 1 (1 * (1 * 1)) = 1 := by simp
      rw [h1, one_mul]
      exact ⟨8 * 2 ^ b, by ring⟩)
    (one_dvd _)
    (by
      -- 2^(b+t) ∣ D' + n
      rw [hc]
      have : 2 ^ b * (q + 1) + (2 - 1) * (1 * 2 ^ (b + 1) * (1 * 1) * (M * q)) =
          2 ^ b * 2 ^ t * (2 * (Y * q) - u) := by
        rw [Nat.mul_sub]; omega
      rw [this]; exact dvd_mul_right _ _)
    (by
      rw [hc1]
      have hval : 2 ^ b * (q + 1) + (2 - 1) * (1 * 2 ^ (b + 1) * (1 * 1) * (M * q)) =
          2 ^ b * 2 ^ t * (2 * (Y * q) - u) := by
        rw [Nat.mul_sub]; omega
      rw [hval]
      intro h
      have hpos : 0 < 2 ^ b * 2 ^ t := by positivity
      have h2 : 2 ∣ 2 * (Y * q) - u := by
        have : 2 ^ b * 2 ^ t * 2 ∣ 2 ^ b * 2 ^ t * (2 * (Y * q) - u) := by
          rw [show 2 ^ b * 2 ^ t * 2 = 2 * (2 ^ b * 2 ^ t) by ring]; exact h
        exact Nat.dvd_of_mul_dvd_mul_left hpos this
      obtain ⟨k', hk'⟩ := hu
      omega)
    (by
      intro p hp hpd
      rw [one_mul] at hpd
      exact absurd (Nat.dvd_one.1 hpd) hp.one_lt.ne')
    (by
      rw [hT']
      refine Nat.Coprime.mul_left hT ?_
      refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) ?_
      · exact Nat.Coprime.mul_right (Nat.coprime_two_left.2 hModd) (Nat.coprime_two_left.2 hqodd)
      · refine Nat.Coprime.mul_right ?_ ?_
        · exact ((hM.coprime_iff_not_dvd).2 hMq).symm
        · refine ((hq.coprime_iff_not_dvd).2 ?_).symm
          intro h
          have := (Nat.dvd_add_right (dvd_refl q)).1 h
          have := Nat.le_of_dvd one_pos this
          have := hq.two_le; omega)
    (by
      rw [hT', hTpow, hb1]
      have hMX : M + 1 = 8 * (2 ^ b * 2 ^ b) := by rw [hM1, hX]
      have hq0 := hq.pos
      have hPP : 1 ≤ 2 ^ b * 2 ^ b := Nat.mul_pos hP hP
      set S := 4 * (2 ^ b * 2 ^ b) * 2 ^ t with hS
      have h16 : 16 * (2 ^ b * 2 ^ b) ≤ S := by rw [hS]; nlinarith
      have hS1 : 1 ≤ S := by omega
      have h2M : 2 * (M * q) + 2 * q = 16 * (2 ^ b * 2 ^ b) * q := by
        have : 2 * (M * q) + 2 * q = 2 * ((M + 1) * q) := by ring
        rw [this, hMX]; ring
      have hle : 16 * (2 ^ b * 2 ^ b) * q ≤ S * q := Nat.mul_le_mul_right _ h16
      have hexp : (S - 1) * (q + 1) + q + 1 = S * q + S := by
        have h1 : S = (S - 1) + 1 := by omega
        generalize S - 1 = S' at *
        rw [h1]; ring
      have hmain : 2 * (M * q) < (S - 1) * (q + 1) := by omega
      have e : 1 * (2 * 2 ^ b) * (1 * 1) * (M * q) = 2 ^ b * (2 * (M * q)) := by ring
      have e' : (S - 1) * (2 ^ b * (q + 1)) = 2 ^ b * ((S - 1) * (q + 1)) := by ring
      rw [e, e']
      exact Nat.mul_lt_mul_of_pos_left hmain (by positivity))
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  have e : 1 * 2 ^ (b + 1) * (1 * 1) * (M * q) = 2 ^ (b + 1) * (M * q) := by ring
  rw [e] at hm
  exact hm

/-- **2-shift theorem.** `n = 2^a R` with `R` odd. Let `O` be odd with `2^a O ∣ τ σ(R)` and
`O ≡ R (mod 4)` (equivalently `O + R ≡ 2 mod 4`). Then the exact exponent of `2` in
`m = (4^(a+1) - 1) 2^a O - n` is `a + 1`, and `m` is a witness as soon as
`gcd((4^(a+1) - 1) O, R) = 1`, `R < (4^(a+1) - 1) O` and `τ ∣ σ(w)` for the odd cofactor `w`.
The Mersenne factor is `2^(2a+2) - 1 = (2^(a+1) - 1)(2^(a+1) + 1)` instead of the saturated
`2^(2a+1) - 1`: the two are coprime, so a prime of `n` cannot obstruct both. -/
theorem two_shift {a R O τ : ℕ} (hR : Odd R)
    (hdiv : 2 ^ a * O ∣ τ * sigma 1 R) (hmod : (O + R) % 4 = 2)
    (hcop : Nat.Coprime ((2 ^ (2 * a + 2) - 1) * O) R)
    (hsize : R < (2 ^ (2 * a + 2) - 1) * O)
    (hτ : ∀ w, (2 ^ (2 * a + 2) - 1) * (2 ^ a * O) - 2 ^ a * R = 2 ^ (a + 1) * w →
      τ ∣ sigma 1 w) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hT' : sigma 1 (2 ^ (a + (a + 1))) = 2 ^ (2 * a + 2) - 1 := by
    have h := sigma_prime_pow_pred Nat.prime_two (a + (a + 1))
    have e : a + (a + 1) + 1 = 2 * a + 2 := by ring
    rw [e] at h
    have : (2 : ℕ) - 1 = 1 := rfl
    rw [this, mul_one] at h
    omega
  have hP : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  obtain ⟨j, hj⟩ : ∃ j, O + R = 4 * j + 2 := ⟨(O + R) / 4, by omega⟩
  have hsum : 2 ^ a * O + (2 - 1) * (1 * 2 ^ a * (1 * 1) * R) = 2 ^ (a + 1) * (2 * j + 1) := by
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e, pow_succ]
    have : 2 ^ a * O + 1 * (1 * 2 ^ a * (1 * 1) * R) = 2 ^ a * (O + R) := by ring
    rw [this, hj]; ring
  have hR2 : ¬ 2 ∣ R := by
    obtain ⟨k, hk⟩ := hR; omega
  have hres := exact_merge_boost (E := 1) (l := 2) (a := a) (c := a + 1) (k := 1) (t := 1)
    (V := R) (D' := 2 ^ a * O) (τ := τ) Nat.prime_two one_pos (by norm_num) (by norm_num) hR2
    (by simp) (by simp) (by simp)
    (by
      have h1 : sigma 1 (1 * (1 * 1)) = 1 := by simp
      rw [h1, one_mul]; exact hdiv)
    (one_dvd _)
    (by
      intro w hw
      rw [hT'] at hw
      have e : 1 * 2 ^ a * (1 * 1) * R = 2 ^ a * R := by ring
      rw [e, mul_one] at hw
      have := hτ w hw
      simpa using this)
    (by rw [hsum]; exact dvd_mul_right _ _)
    (by
      rw [hsum]
      intro h
      have hpos : 0 < 2 ^ (a + 1) := by positivity
      have h2 : 2 ∣ 2 * j + 1 := by
        have : 2 ^ (a + 1) * 2 ∣ 2 ^ (a + 1) * (2 * j + 1) := by
          rw [← pow_succ]; exact h
        exact Nat.dvd_of_mul_dvd_mul_left hpos this
      omega)
    (by
      intro p hp hpd
      rw [one_mul] at hpd
      exact absurd (Nat.dvd_one.1 hpd) hp.one_lt.ne')
    (by
      rw [hT']
      have e : (2 ^ (2 * a + 2) - 1) * (2 ^ a * O) = 2 ^ a * ((2 ^ (2 * a + 2) - 1) * O) := by ring
      rw [e]
      exact Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hR)) hcop)
    (by
      rw [hT']
      have e : 1 * 2 ^ a * (1 * 1) * R = 2 ^ a * R := by ring
      have e' : (2 ^ (2 * a + 2) - 1) * (2 ^ a * O) = 2 ^ a * ((2 ^ (2 * a + 2) - 1) * O) := by ring
      rw [e, e']
      exact Nat.mul_lt_mul_of_pos_left hsize (by positivity))
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  have e : 1 * 2 ^ a * (1 * 1) * R = 2 ^ a * R := by ring
  rw [e] at hm
  exact hm

/-- **2-shift with two options.** If both `O` and `g O` are admissible (`g ≡ 3 mod 4`, for
instance `g = 3` coming from the pairing lemma, or a prime factor `≡ 3 mod 4` of the odd part of
`σ(R)`), then exactly one of them is `≡ R (mod 4)`, so `n = 2^a R` has a witness with no
residue condition on `n`. -/
theorem two_shift_pair {a R O g τ τ' : ℕ} (hR : Odd R) (hO : Odd O) (hg : g % 4 = 3)
    (hdiv : 2 ^ a * O ∣ τ * sigma 1 R) (hdiv' : 2 ^ a * (g * O) ∣ τ' * sigma 1 R)
    (hcop : Nat.Coprime ((2 ^ (2 * a + 2) - 1) * (g * O)) R)
    (hsize : R < (2 ^ (2 * a + 2) - 1) * O)
    (hτ : ∀ w, (2 ^ (2 * a + 2) - 1) * (2 ^ a * O) - 2 ^ a * R = 2 ^ (a + 1) * w →
      τ ∣ sigma 1 w)
    (hτ' : ∀ w, (2 ^ (2 * a + 2) - 1) * (2 ^ a * (g * O)) - 2 ^ a * R = 2 ^ (a + 1) * w →
      τ' ∣ sigma 1 w) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  obtain ⟨r, hr⟩ := hR
  obtain ⟨o, ho⟩ := hO
  have hg1 : 1 ≤ g := by omega
  have hcop1 : Nat.Coprime ((2 ^ (2 * a + 2) - 1) * O) R :=
    Nat.Coprime.coprime_dvd_left ⟨g, by ring⟩ hcop
  have hsize' : R < (2 ^ (2 * a + 2) - 1) * (g * O) := by
    have : (2 ^ (2 * a + 2) - 1) * O ≤ (2 ^ (2 * a + 2) - 1) * (g * O) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left O hg1)
    omega
  have hRodd : Odd R := ⟨r, hr⟩
  by_cases h : (O + R) % 4 = 2
  · exact two_shift hRodd hdiv h hcop1 hsize hτ
  · refine two_shift hRodd hdiv' ?_ hcop hsize' hτ'
    -- O + R ≡ 0 (mod 4) and g ≡ 3, so g O + R ≡ 2 O ≡ 2 (mod 4)
    have h0 : (O + R) % 4 = 0 := by omega
    obtain ⟨u, hu⟩ : ∃ u, g = 4 * u + 3 := ⟨g / 4, by omega⟩
    have : g * O + R = 4 * (u * O + o) + 2 + (O + R) := by rw [hu, ho]; ring
    omega

/-- **Free prime factor theorem.** `n = E · V` with `gcd(V, E) = 1`. Let `d ∣ σ(V)` and let `ℓ`
be a prime not dividing `n` with `ℓ^c ∥ d + (ℓ - 1) n` (for `c ≥ 1` this means `ℓ ∣ n - d`: any
prime factor of `|n - d|` qualifies). If `gcd(σ(ℓ^c) d, V) = 1` and `n < σ(ℓ^c) d`, then
`m = σ(ℓ^c) d - n` is a witness. `E` is arbitrary: in particular the whole power of `2` in `n`
can be left in `E`, and then `ℓ + 1` being even does no harm. -/
theorem free_prime_factor {E V d l c : ℕ} (hl : l.Prime) (hlE : ¬ l ∣ E) (hlV : ¬ l ∣ V)
    (hVE : Nat.Coprime V E) (hd : d ∣ sigma 1 V)
    (hval1 : l ^ c ∣ d + (l - 1) * (E * V)) (hval2 : ¬ l ^ (c + 1) ∣ d + (l - 1) * (E * V))
    (hcop : Nat.Coprime (sigma 1 (l ^ c) * d) V) (hsize : E * V < sigma 1 (l ^ c) * d) :
    ∃ m : ℕ, 0 < m ∧ m + E * V ∣ sigma 1 (m * (E * V)) := by
  have e : E * l ^ 0 * (1 * 1) * V = E * V := by ring
  have hres := exact_merge (E := E) (l := l) (a := 0) (c := c) (k := 1) (t := 1) (V := V)
    (D' := d) hl one_pos hlE (by rw [one_mul]; exact fun h => hl.one_lt.ne' (Nat.dvd_one.1 h))
    hlV (by simp) (by simp) hVE
    (by
      have h1 : sigma 1 (1 * (1 * 1)) = 1 := by simp
      rw [h1, one_mul]; exact hd)
    (one_dvd _) (by rw [e]; exact hval1) (by rw [e]; exact hval2)
    (by
      intro p hp hpd
      rw [one_mul] at hpd
      exact absurd (Nat.dvd_one.1 hpd) hp.one_lt.ne')
    (by rw [zero_add]; exact hcop) (by rw [zero_add, e]; exact hsize)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [e] at hm
  exact hm

/-- Mersenne block `4 · 31`, tower class: for a prime `q ≡ 1 (mod 3)`, `q ≢ 4 (mod 9)`,
`31 ∤ q + 1`, the number `m = 4 q + 128` is a witness for `n = 124 q`
(`m + n = σ(3) σ(31 q) = 128 (q + 1)`; the new prime `3` supplies the missing factor `4`). -/
theorem block124_three {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1) (hq9 : q % 9 ≠ 4)
    (hq31 : ¬ 31 ∣ q + 1) (hne : q ≠ 31) :
    ∃ m : ℕ, 0 < m ∧ m + 4 * (31 * q) ∣ sigma 1 (m * (4 * (31 * q))) := by
  have p31 : Nat.Prime 31 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hqodd := hq.odd_of_ne_two hq2
  have c31q : Nat.Coprime 31 q := (Nat.coprime_primes p31 hq).2 (fun h => hne h.symm)
  have hs : sigma 1 (31 * q) = 32 * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c31q, sigma_one_apply, sigma_one_apply,
      p31.sum_divisors, hq.sum_divisors]
  have hs3 : sigma 1 (3 ^ 1) = 4 := by decide
  have hq3' : ¬ 3 ∣ q := fun h => by omega
  refine free_prime_factor (E := 4) (V := 31 * q) (d := 32 * (q + 1)) (l := 3) (c := 1) p3
    (by norm_num) ?_ ?_ (by rw [hs]) ?_ ?_ ?_ ?_
  · intro h
    rcases (p3.dvd_mul).1 h with h | h
    · norm_num at h
    · exact hq3' h
  · refine Nat.Coprime.mul_left (by norm_num) ?_
    obtain ⟨k, hk⟩ := hqodd
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ⟨k, hk⟩)
  · exact ⟨(280 * q + 32) / 3, by omega⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · rw [hs3]
    have h31 : Nat.Coprime (4 * (32 * (q + 1))) 31 := by
      refine Nat.Coprime.mul_left (by norm_num) (Nat.Coprime.mul_left (by norm_num) ?_)
      exact ((p31.coprime_iff_not_dvd).2 hq31).symm
    have hqq : Nat.Coprime (4 * (32 * (q + 1))) q := by
      have h2 : Nat.Coprime 2 q := Nat.coprime_two_left.2 hqodd
      refine Nat.Coprime.mul_left ?_ (Nat.Coprime.mul_left ?_ ?_)
      · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.Coprime.pow_left _ h2
      · rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact Nat.Coprime.pow_left _ h2
      · refine ((hq.coprime_iff_not_dvd).2 ?_).symm
        intro h
        have := (Nat.dvd_add_right (dvd_refl q)).1 h
        have := Nat.le_of_dvd one_pos this
        have := hq.two_le; omega
    exact Nat.Coprime.mul_right h31 hqq
  · rw [hs3]; omega

end A248008

#print axioms A248008.mersenne_block_prime
#print axioms A248008.two_shift
#print axioms A248008.two_shift_pair
#print axioms A248008.free_prime_factor
#print axioms A248008.block124_three
