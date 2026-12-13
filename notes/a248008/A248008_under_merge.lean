import ClassPP

/-!
# A248008: one under-saturated prime power

`under_merge`: `n = E ℓ^a K V` (pairwise coprime, `ℓ` prime), `D' ∣ σ(K²) σ(V)` with `K ∣ D'`,
and `ℓ^b ∥ D'` with `b < a`.  Then `m = σ(ℓ^(a+b)) D' - n` is exactly divisible by `ℓ^b`, and it
is a witness as soon as every prime of `K` is saturated for `D = σ(ℓ^(a+b)) D'`
(`K p ∣ D`), `gcd(D, V) = 1` and `n < D`.  Here `m n = ℓ^(a+b) K² V w`.

This is the case `c = b` of `exact_merge` (Lemma D): the valuation `c` of `D' + (ℓ - 1) n` is
forced to be `b` because `b < a`.  `b = 0` says that `ℓ^a` is unmerged; `b ≥ 1` is the new case
(e.g. `4 ∥ n` with `2 ∥ σ(V)`: then `m n` contains `2³`, `D = 15 D'`).  The case `b = a`
(a critical prime power) is not covered: there `c` depends on `n`.

`exact_merge_g` / `under_merge_g`: the same with `D = T' D'` for a cofactor `T'` of
`σ(ℓ^(a+c)) = g T'`; the valuation is that of `D' + g (ℓ - 1) n`.  This removes Mersenne-type
collisions (a prime of `V` dividing `σ(ℓ^(a+c))`), e.g. `n = 45`: `ℓ = 3`, `a = 2`, `c = 1`,
`V = 5`, `σ(27) = 40 = 5 · 8`, `D' = 6`, `D = 48`, `m = 3`.
-/

open ArithmeticFunction

namespace A248008

/-- **Exact merge with a removed factor** (Lemma D with collision removal).  As `exact_merge`,
but only a cofactor `T'` of `σ(ℓ^(a+c)) = g T'` is used: `D = T' D'`.  The valuation condition
becomes `ℓ^c ∥ D' + g (ℓ - 1) n`.  Use: when a prime of `V` divides `σ(ℓ^(a+c))`, put it into
`g`; then `gcd(D, V) = 1` can still hold.  `g = 1` is `exact_merge`. -/
theorem exact_merge_g {E l a c k t V D' g T' : ℕ} (hl : l.Prime) (hk : 0 < k)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ k * t) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : k ∣ D')
    (hg : sigma 1 (l ^ (a + c)) = g * T')
    (hval1 : l ^ c ∣ D' + g * ((l - 1) * (E * l ^ a * (k * t) * V)))
    (hval2 : ¬ l ^ (c + 1) ∣ D' + g * ((l - 1) * (E * l ^ a * (k * t) * V)))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ T' * D') ∨ (¬ p ∣ t ∧ k * p ∣ T' * D'))
    (hcop : Nat.Coprime (T' * D') V)
    (hsize : E * l ^ a * (k * t) * V < T' * D') :
    ∃ m : ℕ, 0 < m ∧
      m + E * l ^ a * (k * t) * V ∣ sigma 1 (m * (E * l ^ a * (k * t) * V)) := by
  set n := E * l ^ a * (k * t) * V with hn
  set D := T' * D' with hD
  have hl2 := hl.two_le
  have hTeq : g * T' * (l - 1) + 1 = l ^ (a + c + 1) := by
    rw [← hg]; exact sigma_prime_pow_pred hl (a + c)
  have hlg : ¬ l ∣ g := by
    intro h
    have h1 : l ∣ g * T' * (l - 1) := (h.mul_right T').mul_right _
    have h2 : l ∣ l ^ (a + c + 1) := dvd_pow_self l (by omega)
    rw [← hTeq] at h2
    exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2))
  -- (ℓ - 1) m + (D' + (ℓ - 1) n) = ℓ^(a+c+1) D'
  have hmain : g * ((l - 1) * (D - n)) + (D' + g * ((l - 1) * n)) = l ^ (a + c + 1) * D' := by
    have hle : (l - 1) * n ≤ (l - 1) * D := Nat.mul_le_mul_left _ hsize.le
    have e1 : (l - 1) * (D - n) = (l - 1) * D - (l - 1) * n := Nat.mul_sub _ _ _
    have e2 : g * ((l - 1) * D) + D' = l ^ (a + c + 1) * D' := by
      rw [← hTeq, hD]; ring
    have e3 : g * ((l - 1) * (D - n)) + g * ((l - 1) * n) = g * ((l - 1) * D) := by
      rw [← Nat.mul_add, e1, Nat.sub_add_cancel hle]
    omega
  have clc : ∀ j, Nat.Coprime (l ^ j) (g * (l - 1)) := fun j =>
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ((hl.coprime_iff_not_dvd).2 hlg)
      ((hl.coprime_iff_not_dvd).2
        (fun h => by have := Nat.le_of_dvd (by omega) h; omega)))
  have hpow1 : l ^ c ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hpow2 : l ^ (c + 1) ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hlm : l ^ c ∣ D - n := by
    have : l ^ c ∣ g * ((l - 1) * (D - n)) := by
      rw [← hmain] at hpow1
      exact (Nat.dvd_add_left hval1).1 hpow1
    rw [← mul_assoc] at this
    exact (clc c).dvd_of_dvd_mul_left this
  have hlm' : ¬ l ^ (c + 1) ∣ D - n := by
    intro h
    apply hval2
    rw [← hmain] at hpow2
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)).1 hpow2
  have hkn : k ∣ n := ⟨E * l ^ a * t * V, by rw [hn]; ring⟩
  have hkm : k ∣ D - n := Nat.dvd_sub (Dvd.dvd.mul_left hkD _) hkn
  have clk : Nat.Coprime l k := (hl.coprime_iff_not_dvd).2 (fun h => hlK (Dvd.dvd.mul_right h _))
  obtain ⟨w, hw⟩ : l ^ c * k ∣ D - n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ clk) hlm hkm
  refine ⟨D - n, by omega, ?_⟩
  have hlw : ¬ l ∣ w := by
    rintro ⟨u, rfl⟩
    exact hlm' ⟨k * u, by rw [hw]; ring⟩
  have hmV : Nat.Coprime (D - n) V := by
    have e : D - n + E * l ^ a * (k * t) * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - n) V (E * l ^ a * (k * t)), e]
    exact hcop
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have cwK : Nat.Coprime w (k * t) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have h1' : k * p ∣ D - n := by
      obtain ⟨u, rfl⟩ := hpw
      exact ⟨l ^ c * u, by rw [hw]; ring⟩
    rcases hprimes p hp hpK with ⟨hpt, hlow⟩ | ⟨hpt, hps⟩
    · apply hlow
      obtain ⟨u, hu⟩ := hpt
      have hkpn : k * p ∣ n := ⟨E * l ^ a * u * V, by rw [hn, hu]; ring⟩
      have e : D = (D - n) + n := by omega
      rw [e]; exact Nat.dvd_add h1' hkpn
    · have h3' : k * p ∣ k * (E * l ^ a * t * V) := by
        have e : k * (E * l ^ a * t * V) = D - (D - n) := by
          have : k * (E * l ^ a * t * V) = n := by rw [hn]; ring
          omega
        rw [e]; exact Nat.dvd_sub hps h1'
      have hp4 : p ∣ E * l ^ a * t * V := Nat.dvd_of_mul_dvd_mul_left hk h3'
      have hpl : p ≠ l := by
        rintro rfl; exact hlK hpK
      rcases (hp.dvd_mul).1 hp4 with h5 | hpV
      · rcases (hp.dvd_mul).1 h5 with h6 | hpt'
        · rcases (hp.dvd_mul).1 h6 with hpE | hpla
          · have := Nat.dvd_gcd hpK hpE
            rw [hKE] at this
            exact hp.one_lt.ne' (Nat.dvd_one.1 this)
          · exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hpla))
        · exact hpt hpt'
      · have := Nat.dvd_gcd hpK hpV
        rw [hKV] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have clE : Nat.Coprime l E := (hl.coprime_iff_not_dvd).2 hlE
  have clw : Nat.Coprime l w := (hl.coprime_iff_not_dvd).2 hlw
  have clV : Nat.Coprime l V := (hl.coprime_iff_not_dvd).2 hlV
  have clK : Nat.Coprime l (k * t) := (hl.coprime_iff_not_dvd).2 hlK
  have ckE : Nat.Coprime k E := Nat.Coprime.coprime_mul_right hKE
  have ckV : Nat.Coprime k V := Nat.Coprime.coprime_mul_right hKV
  have cwk : Nat.Coprime w k := Nat.Coprime.coprime_mul_right_right cwK
  have key : (D - n) * n = l ^ (a + c) * (k * (k * t) * V) * (E * w) := by
    rw [hw, hn, pow_add]; ring
  have cA : Nat.Coprime (k * (k * t) * V) (E * w) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right ckE cwk.symm)
        (Nat.Coprime.mul_right hKE cwK.symm))
      (Nat.Coprime.mul_right hVE cwV.symm)
  have c1 : Nat.Coprime (l ^ (a + c) * (k * (k * t) * V)) (E * w) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right clE clw)) cA
  have c2 : Nat.Coprime (l ^ (a + c)) (k * (k * t) * V) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.mul_right clk clK) clV)
  have c3 : Nat.Coprime (k * (k * t)) V := Nat.Coprime.mul_left ckV hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c3, show D - n + n = D by omega, hD, hg]
  have hfin : T' * D' ∣ g * T' * (sigma 1 (k * (k * t)) * sigma 1 V) := by
    rw [mul_assoc]; exact (Nat.mul_dvd_mul_left T' hDd).mul_left g
  exact hfin.mul_right _

theorem under_merge {E l a b K V D' : ℕ} (hl : l.Prime) (hK : 0 < K) (hb : b < a)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ K) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D')
    (hb1 : l ^ b ∣ D') (hb2 : ¬ l ^ (b + 1) ∣ D')
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ sigma 1 (l ^ (a + b)) * D')
    (hcop : Nat.Coprime (sigma 1 (l ^ (a + b)) * D') V)
    (hsize : E * l ^ a * K * V < sigma 1 (l ^ (a + b)) * D') :
    ∃ m : ℕ, 0 < m ∧ m + E * l ^ a * K * V ∣ sigma 1 (m * (E * l ^ a * K * V)) := by
  have hn : ∀ j, j ≤ a → l ^ j ∣ (l - 1) * (E * l ^ a * K * V) := fun j hj =>
    dvd_mul_of_dvd_right
      (((dvd_mul_of_dvd_right (pow_dvd_pow l hj) E).mul_right K).mul_right V) _
  have h := exact_merge (E := E) (l := l) (a := a) (c := b) (k := K) (t := 1) (V := V)
    (D' := D') hl hK hlE (by rwa [mul_one]) hlV (by rwa [mul_one]) (by rwa [mul_one]) hVE
    (by rw [mul_one, ← pow_two]; exact hDd) hKD
    (by rw [mul_one]; exact dvd_add hb1 (hn b hb.le))
    (by
      rw [mul_one]
      intro h
      have h1 := Nat.dvd_sub h (hn (b + 1) hb)
      rw [Nat.add_sub_cancel] at h1
      exact hb2 h1)
    (by
      intro p hp hpK
      rw [mul_one] at hpK
      exact Or.inr ⟨fun h1 => hp.one_lt.ne' (Nat.dvd_one.1 h1), hsat p hp hpK⟩)
    hcop (by rw [mul_one]; exact hsize)
  rwa [mul_one] at h

/-- `under_merge` with a removed factor: `σ(ℓ^(a+b)) = g T'`, `D = T' D'`. -/
theorem under_merge_g {E l a b K V D' g T' : ℕ} (hl : l.Prime) (hK : 0 < K) (hb : b < a)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ K) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D')
    (hb1 : l ^ b ∣ D') (hb2 : ¬ l ^ (b + 1) ∣ D')
    (hg : sigma 1 (l ^ (a + b)) = g * T')
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ T' * D')
    (hcop : Nat.Coprime (T' * D') V)
    (hsize : E * l ^ a * K * V < T' * D') :
    ∃ m : ℕ, 0 < m ∧ m + E * l ^ a * K * V ∣ sigma 1 (m * (E * l ^ a * K * V)) := by
  have hn : ∀ j, j ≤ a → l ^ j ∣ g * ((l - 1) * (E * l ^ a * K * V)) := fun j hj =>
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (((dvd_mul_of_dvd_right (pow_dvd_pow l hj) E).mul_right K).mul_right V) _) _
  have h := exact_merge_g (E := E) (l := l) (a := a) (c := b) (k := K) (t := 1) (V := V)
    (D' := D') (g := g) (T' := T') hl hK hlE (by rwa [mul_one]) hlV (by rwa [mul_one]) (by rwa [mul_one]) hVE
    (by rw [mul_one, ← pow_two]; exact hDd) hKD hg
    (by rw [mul_one]; exact dvd_add hb1 (hn b hb.le))
    (by
      rw [mul_one]
      intro h
      have h1 := Nat.dvd_sub h (hn (b + 1) hb)
      rw [Nat.add_sub_cancel] at h1
      exact hb2 h1)
    (by
      intro p hp hpK
      rw [mul_one] at hpK
      exact Or.inr ⟨fun h1 => hp.one_lt.ne' (Nat.dvd_one.1 h1), hsat p hp hpK⟩)
    hcop (by rw [mul_one]; exact hsize)
  rwa [mul_one] at h

end A248008

#print axioms A248008.under_merge
#print axioms A248008.exact_merge_g
#print axioms A248008.under_merge_g
