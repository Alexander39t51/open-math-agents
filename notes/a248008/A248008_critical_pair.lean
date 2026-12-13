import ClassUnder

/-!
# A248008: a critical prime power, handled by two options

`n = E · ℓ^a · K · V` and `ℓ^a ∥ D'` (the "critical" case that `under_merge` leaves out).
Write `D' = ℓ^a u`.  With `c = a` (`ℓ` odd) or `c = a + 1` (`ℓ = 2`), `σ(ℓ^(a+c)) = g T'`,
`D = T' D'`, the number `m = D - n` is a witness as soon as

* `ℓ` odd: `ℓ ∤ u + g (ℓ - 1) E K V`      (`critical_odd_g`),
* `ℓ = 2`: `u + g E K V ≡ 2 (mod 4)`       (`critical_two_g`).

Both conditions depend on `n`, but two options decide them:

* `critical_pair_odd`: `u₁ ≢ u₂ (mod ℓ)` (for instance `D₂ = 2 D₁`): at most one option fails;
* `critical_pair_two`: `u₁` odd and `u₁ + u₂ ≡ 0 (mod 4)` (for instance `D₂ = 3 D₁`):
  exactly one option has `u + g E K V ≡ 2 (mod 4)`.
* `critical_pair_odd_gg`, `critical_pair_two_gg`: the two options may also differ in the removed
  factor `g`; conditions `u₁ g₂ ≢ u₂ g₁ (mod ℓ)` and `u₁ + g₁ + u₂ + g₂ ≡ 2 (mod 4)`.  For
  `ℓ = 2` the pair `g = 1`, `g = 3` on the same `D'` always qualifies (`3 ∣ 2^(2a+2) - 1`).
-/

open ArithmeticFunction

namespace A248008

/-- Critical odd prime power: `ℓ^a ∥ n`, `D' = ℓ^a u`, `c = a`. -/
theorem critical_odd_g {E l a K V u g T' : ℕ} (hl : l.Prime) (hK : 0 < K)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ K) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hDd : l ^ a * u ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ l ^ a * u)
    (hg : sigma 1 (l ^ (a + a)) = g * T')
    (hval : ¬ l ∣ u + g * ((l - 1) * (E * K * V)))
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * (l ^ a * u))
    (hcop : Nat.Coprime (T' * (l ^ a * u)) V)
    (hsize : E * l ^ a * K * V < T' * (l ^ a * u)) :
    ∃ m : ℕ, 0 < m ∧ m + E * l ^ a * K * V ∣ sigma 1 (m * (E * l ^ a * K * V)) := by
  have key : l ^ a * u + g * ((l - 1) * (E * l ^ a * (K * 1) * V))
      = l ^ a * (u + g * ((l - 1) * (E * K * V))) := by ring
  have h := exact_merge_g (E := E) (l := l) (a := a) (c := a) (k := K) (t := 1) (V := V)
    (D' := l ^ a * u) (g := g) (T' := T') hl hK hlE (by rwa [mul_one]) hlV (by rwa [mul_one])
    (by rwa [mul_one]) hVE
    (by rw [mul_one, ← pow_two]; exact hDd) hKD hg
    (by rw [key]; exact dvd_mul_right _ _)
    (by
      rw [key, pow_succ]
      intro h
      exact hval (Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos a) h))
    (by
      intro p hp hpK
      rw [mul_one] at hpK
      exact Or.inr ⟨fun h1 => hp.one_lt.ne' (Nat.dvd_one.1 h1), hsat p hp hpK⟩)
    hcop (by rw [mul_one]; exact hsize)
  rwa [mul_one] at h

/-- Critical power of two: `2^a ∥ n`, `D' = 2^a u`, `c = a + 1`. -/
theorem critical_two_g {E a K V u g T' : ℕ} (hK : 0 < K)
    (hlE : ¬ 2 ∣ E) (hlK : ¬ 2 ∣ K) (hlV : ¬ 2 ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hDd : 2 ^ a * u ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ 2 ^ a * u)
    (hg : sigma 1 (2 ^ (a + (a + 1))) = g * T')
    (hval : (u + g * (E * K * V)) % 4 = 2)
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * (2 ^ a * u))
    (hcop : Nat.Coprime (T' * (2 ^ a * u)) V)
    (hsize : E * 2 ^ a * K * V < T' * (2 ^ a * u)) :
    ∃ m : ℕ, 0 < m ∧ m + E * 2 ^ a * K * V ∣ sigma 1 (m * (E * 2 ^ a * K * V)) := by
  have key : 2 ^ a * u + g * ((2 - 1) * (E * 2 ^ a * (K * 1) * V))
      = 2 ^ a * (u + g * (E * K * V)) := by
    have e1 : (2 : ℕ) - 1 = 1 := rfl
    rw [e1]; ring
  have h2 : 2 ∣ u + g * (E * K * V) := by omega
  have h := exact_merge_g (E := E) (l := 2) (a := a) (c := a + 1) (k := K) (t := 1) (V := V)
    (D' := 2 ^ a * u) (g := g) (T' := T') Nat.prime_two hK hlE (by rwa [mul_one]) hlV
    (by rwa [mul_one]) (by rwa [mul_one]) hVE
    (by rw [mul_one, ← pow_two]; exact hDd) hKD hg
    (by rw [key, pow_succ]; exact Nat.mul_dvd_mul_left _ h2)
    (by
      rw [key]
      intro h
      have e : 2 ^ (a + 1 + 1) = 2 ^ a * 4 := by ring
      rw [e] at h
      have h4 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num : 0 < 2) a) h
      omega)
    (by
      intro p hp hpK
      rw [mul_one] at hpK
      exact Or.inr ⟨fun h1 => hp.one_lt.ne' (Nat.dvd_one.1 h1), hsat p hp hpK⟩)
    hcop (by rw [mul_one]; exact hsize)
  rwa [mul_one] at h

/-- **Two options decide a critical odd prime power.**  `D₁ = ℓ^a u₁`, `D₂ = ℓ^a u₂` with
`u₁ ≢ u₂ (mod ℓ)`: one of `T' D₁ - n`, `T' D₂ - n` is a witness. -/
theorem critical_pair_odd {E l a K V u1 u2 g T' : ℕ} (hl : l.Prime) (hK : 0 < K)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ K) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hg : sigma 1 (l ^ (a + a)) = g * T')
    (hpair : u1 % l ≠ u2 % l)
    (hDd1 : l ^ a * u1 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD1 : K ∣ l ^ a * u1)
    (hDd2 : l ^ a * u2 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD2 : K ∣ l ^ a * u2)
    (hsat1 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * (l ^ a * u1))
    (hsat2 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * (l ^ a * u2))
    (hcop1 : Nat.Coprime (T' * (l ^ a * u1)) V) (hcop2 : Nat.Coprime (T' * (l ^ a * u2)) V)
    (hsize1 : E * l ^ a * K * V < T' * (l ^ a * u1))
    (hsize2 : E * l ^ a * K * V < T' * (l ^ a * u2)) :
    ∃ m : ℕ, 0 < m ∧ m + E * l ^ a * K * V ∣ sigma 1 (m * (E * l ^ a * K * V)) := by
  by_cases h1 : l ∣ u1 + g * ((l - 1) * (E * K * V))
  · have h2 : ¬ l ∣ u2 + g * ((l - 1) * (E * K * V)) := by
      intro h2
      have h : u1 + g * ((l - 1) * (E * K * V)) ≡ u2 + g * ((l - 1) * (E * K * V)) [MOD l] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]
      exact hpair (Nat.ModEq.add_right_cancel' _ h)
    exact critical_odd_g hl hK hlE hlK hlV hKV hKE hVE hDd2 hKD2 hg h2 hsat2 hcop2 hsize2
  · exact critical_odd_g hl hK hlE hlK hlV hKV hKE hVE hDd1 hKD1 hg h1 hsat1 hcop1 hsize1

/-- **Two options decide a critical power of two.**  `D₁ = 2^a u₁`, `D₂ = 2^a u₂` with `u₁` odd
and `4 ∣ u₁ + u₂` (for instance `u₂ = 3 u₁`): one of `T' D₁ - n`, `T' D₂ - n` is a witness,
where `σ(2^(2a+1)) = g T'`. -/
theorem critical_pair_two {E a K V u1 u2 g T' : ℕ} (hK : 0 < K)
    (hlE : ¬ 2 ∣ E) (hlK : ¬ 2 ∣ K) (hlV : ¬ 2 ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hg : sigma 1 (2 ^ (a + (a + 1))) = g * T')
    (hu1 : u1 % 2 = 1) (hpair : (u1 + u2) % 4 = 0)
    (hDd1 : 2 ^ a * u1 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD1 : K ∣ 2 ^ a * u1)
    (hDd2 : 2 ^ a * u2 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD2 : K ∣ 2 ^ a * u2)
    (hsat1 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * (2 ^ a * u1))
    (hsat2 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * (2 ^ a * u2))
    (hcop1 : Nat.Coprime (T' * (2 ^ a * u1)) V) (hcop2 : Nat.Coprime (T' * (2 ^ a * u2)) V)
    (hsize1 : E * 2 ^ a * K * V < T' * (2 ^ a * u1))
    (hsize2 : E * 2 ^ a * K * V < T' * (2 ^ a * u2)) :
    ∃ m : ℕ, 0 < m ∧ m + E * 2 ^ a * K * V ∣ sigma 1 (m * (E * 2 ^ a * K * V)) := by
  -- g is odd
  have hgodd : g % 2 = 1 := by
    have h := sigma_prime_pow_pred Nat.prime_two (a + (a + 1))
    rw [hg] at h
    have e2 : 2 ^ (a + (a + 1) + 1) = 2 * 2 ^ (a + (a + 1)) := by ring
    by_contra hc
    have h2 : 2 ∣ g := by omega
    obtain ⟨v, rfl⟩ := h2
    have h3 : 2 * v * T' * (2 - 1) = 2 * (v * T') := by
      have e1 : (2 : ℕ) - 1 = 1 := rfl
      rw [e1]; ring
    rw [h3, e2] at h
    omega
  -- E K V is odd
  have hN : (E * K * V) % 2 = 1 := by
    have h : ¬ 2 ∣ E * K * V := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
      · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
        · exact hlE h
        · exact hlK h
      · exact hlV h
    omega
  have hw : (g * (E * K * V)) % 2 = 1 := by rw [Nat.mul_mod, hgodd, hN]
  by_cases h1 : (u1 + g * (E * K * V)) % 4 = 2
  · exact critical_two_g hK hlE hlK hlV hKV hKE hVE hDd1 hKD1 hg h1 hsat1 hcop1 hsize1
  · have h2 : (u2 + g * (E * K * V)) % 4 = 2 := by omega
    exact critical_two_g hK hlE hlK hlV hKV hKE hVE hDd2 hKD2 hg h2 hsat2 hcop2 hsize2

/-- A divisor of `σ(2^k)` is odd. -/
lemma odd_of_sigma_two_pow {k g T' : ℕ} (hg : sigma 1 (2 ^ k) = g * T') : g % 2 = 1 := by
  have h := sigma_prime_pow_pred Nat.prime_two k
  rw [hg] at h
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  by_contra hc
  have h2 : 2 ∣ g := by omega
  obtain ⟨v, rfl⟩ := h2
  have h3 : 2 * v * T' * (2 - 1) = 2 * (v * T') := by
    have e1 : (2 : ℕ) - 1 = 1 := rfl
    rw [e1]; ring
  rw [h3, e2] at h
  omega

/-- **Two options decide a critical odd prime power, general form.**  The options may differ in
`D' = ℓ^a uᵢ` and in the removed factor `gᵢ` of `σ(ℓ^(2a)) = gᵢ Tᵢ`.  If
`u₁ g₂ ≢ u₂ g₁ (mod ℓ)`, one of `Tᵢ ℓ^a uᵢ - n` is a witness. -/
theorem critical_pair_odd_gg {E l a K V u1 u2 g1 g2 T1 T2 : ℕ} (hl : l.Prime) (hK : 0 < K)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ K) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hg1 : sigma 1 (l ^ (a + a)) = g1 * T1) (hg2 : sigma 1 (l ^ (a + a)) = g2 * T2)
    (hpair : (u1 * g2) % l ≠ (u2 * g1) % l)
    (hDd1 : l ^ a * u1 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD1 : K ∣ l ^ a * u1)
    (hDd2 : l ^ a * u2 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD2 : K ∣ l ^ a * u2)
    (hsat1 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T1 * (l ^ a * u1))
    (hsat2 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T2 * (l ^ a * u2))
    (hcop1 : Nat.Coprime (T1 * (l ^ a * u1)) V) (hcop2 : Nat.Coprime (T2 * (l ^ a * u2)) V)
    (hsize1 : E * l ^ a * K * V < T1 * (l ^ a * u1))
    (hsize2 : E * l ^ a * K * V < T2 * (l ^ a * u2)) :
    ∃ m : ℕ, 0 < m ∧ m + E * l ^ a * K * V ∣ sigma 1 (m * (E * l ^ a * K * V)) := by
  by_cases h1 : l ∣ u1 + g1 * ((l - 1) * (E * K * V))
  · have h2 : ¬ l ∣ u2 + g2 * ((l - 1) * (E * K * V)) := by
      intro h2
      have e1 : u1 * g2 + g1 * g2 * ((l - 1) * (E * K * V))
          = g2 * (u1 + g1 * ((l - 1) * (E * K * V))) := by ring
      have e2 : u2 * g1 + g1 * g2 * ((l - 1) * (E * K * V))
          = g1 * (u2 + g2 * ((l - 1) * (E * K * V))) := by ring
      have h : u1 * g2 + g1 * g2 * ((l - 1) * (E * K * V))
          ≡ u2 * g1 + g1 * g2 * ((l - 1) * (E * K * V)) [MOD l] := by
        unfold Nat.ModEq
        rw [e1, e2, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h1 _),
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2 _)]
      exact hpair (Nat.ModEq.add_right_cancel' _ h)
    exact critical_odd_g hl hK hlE hlK hlV hKV hKE hVE hDd2 hKD2 hg2 h2 hsat2 hcop2 hsize2
  · exact critical_odd_g hl hK hlE hlK hlV hKV hKE hVE hDd1 hKD1 hg1 h1 hsat1 hcop1 hsize1

/-- **Two options decide a critical power of two, general form.**  Options `D' = 2^a uᵢ` and
removed factors `gᵢ` of `σ(2^(2a+1)) = gᵢ Tᵢ`, with `u₁` odd and
`u₁ + g₁ + u₂ + g₂ ≡ 2 (mod 4)`.  Examples: the same `g` and `u₂ = 3 u₁`; or the same `u` and
`g₁ = 1`, `g₂ = 3` (note `3 ∣ σ(2^(2a+1))` always). -/
theorem critical_pair_two_gg {E a K V u1 u2 g1 g2 T1 T2 : ℕ} (hK : 0 < K)
    (hlE : ¬ 2 ∣ E) (hlK : ¬ 2 ∣ K) (hlV : ¬ 2 ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hg1 : sigma 1 (2 ^ (a + (a + 1))) = g1 * T1) (hg2 : sigma 1 (2 ^ (a + (a + 1))) = g2 * T2)
    (hu1 : u1 % 2 = 1) (hpair : (u1 + g1 + u2 + g2) % 4 = 2)
    (hDd1 : 2 ^ a * u1 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD1 : K ∣ 2 ^ a * u1)
    (hDd2 : 2 ^ a * u2 ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD2 : K ∣ 2 ^ a * u2)
    (hsat1 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T1 * (2 ^ a * u1))
    (hsat2 : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T2 * (2 ^ a * u2))
    (hcop1 : Nat.Coprime (T1 * (2 ^ a * u1)) V) (hcop2 : Nat.Coprime (T2 * (2 ^ a * u2)) V)
    (hsize1 : E * 2 ^ a * K * V < T1 * (2 ^ a * u1))
    (hsize2 : E * 2 ^ a * K * V < T2 * (2 ^ a * u2)) :
    ∃ m : ℕ, 0 < m ∧ m + E * 2 ^ a * K * V ∣ sigma 1 (m * (E * 2 ^ a * K * V)) := by
  have hg1o := odd_of_sigma_two_pow hg1
  have hg2o := odd_of_sigma_two_pow hg2
  have hN : (E * K * V) % 2 = 1 := by
    have h : ¬ 2 ∣ E * K * V := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
      · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
        · exact hlE h
        · exact hlK h
      · exact hlV h
    omega
  have hm1 : (g1 * (E * K * V)) % 4 = ((g1 % 4) * ((E * K * V) % 4)) % 4 := Nat.mul_mod _ _ _
  have hm2 : (g2 * (E * K * V)) % 4 = ((g2 % 4) * ((E * K * V) % 4)) % 4 := Nat.mul_mod _ _ _
  have hN4 : (E * K * V) % 4 = 1 ∨ (E * K * V) % 4 = 3 := by omega
  by_cases h1 : (u1 + g1 * (E * K * V)) % 4 = 2
  · exact critical_two_g hK hlE hlK hlV hKV hKE hVE hDd1 hKD1 hg1 h1 hsat1 hcop1 hsize1
  · have h2 : (u2 + g2 * (E * K * V)) % 4 = 2 := by
      rcases hN4 with h4 | h4
      · rw [h4] at hm1 hm2; omega
      · rw [h4] at hm1 hm2; omega
    exact critical_two_g hK hlE hlK hlV hKV hKE hVE hDd2 hKD2 hg2 h2 hsat2 hcop2 hsize2

end A248008

#print axioms A248008.critical_odd_g
#print axioms A248008.critical_two_g
#print axioms A248008.critical_pair_odd
#print axioms A248008.critical_pair_two
#print axioms A248008.critical_pair_odd_gg
#print axioms A248008.critical_pair_two_gg
