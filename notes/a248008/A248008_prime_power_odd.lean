import PPEven
import TwoR

/-!
# A248008 for `n = 2^a p^k`, `k` odd

`p` an odd prime, `R = p^k`, `S = σ(R) = 2^v s` with `s` odd (`v ≥ 1`), `M(e) = 2^e - 1`.

* Shape I (`odd_shape1`): `m = 2^i w`, `w = M(a+i+1) s - 2^(a-i) R`, `i = v - d < a`, when
  `p ∤ M(a+i+1)` and `w > 0`.  Then `m + n = 2^i M(a+i+1) s` divides `σ(2^(a+i) R)`.
  Used with `d = 0` (A0), `d = 1` (A1, E0) and `d = 2` (E2).
* Shape II (`odd_shape2`): `v > a`, `p ∤ M(2a+1)`: `m = M(2a+1) S - n = 2^a w`.
* E1 (`odd_E1`): `v = a`, `p ≡ 3 (mod 4)`, `p ∤ M(2a+1)`: `m = 2 M(2a+1) S - n = 2^a w`,
  `w ≡ 3 (mod 4)`.
* G5 (`odd_G5`): `n = 4 · 5^k`, `v = 2`: `m = 5^k - 1 = 4w`, `w ≡ 3 (mod 4)`.
* `a = v = 1`: the `n = 2R` lemmas `two_R_mod_one`, `two_R_mod_two`.

Main statement: `two_pow_mul_prime_odd_pow`, every `n = 2^a p^k` with `k` odd, unless
`p ∣ 2^(2a+1) - 1` and `2^(a+1) ∣ σ(p^k)`.
-/

open ArithmeticFunction

namespace A248008.PP

lemma odd_mersenne {e : ℕ} (he : 1 ≤ e) : Odd (2 ^ e - 1) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  have e1 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
  exact ⟨2 ^ f - 1, by omega⟩

lemma pow_le_mersenne {a e : ℕ} (h : a < e) : 2 ^ a ≤ 2 ^ e - 1 :=
  Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by norm_num) h)

lemma sigma_prime_pow_succ' {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = p ^ (k + 1) + sigma 1 (p ^ k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, add_comm]

lemma succ_dvd_sigma_odd_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    p + 1 ∣ sigma 1 (p ^ (2 * i + 1)) := by
  induction i with
  | zero =>
    rw [sigma_prime_pow_succ hp]
    simp
  | succ i ih =>
    have e : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
    rw [e, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    have e2 : p * (p * sigma 1 (p ^ (2 * i + 1)) + 1) + 1
        = p * p * sigma 1 (p ^ (2 * i + 1)) + (p + 1) := by ring
    rw [e2]
    exact Dvd.dvd.add (Dvd.dvd.mul_left ih _) dvd_rfl

/-- Shape I. `S = 2^(i+d) s`, `n = 2^(i+g) R`, `m = 2^i w`, `w = M(2i+g+1) s - 2^g R`. -/
theorem odd_shape1 {i g d p k s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (hS : sigma 1 (p ^ k) = 2 ^ (i + d) * s) (hs : Odd s)
    (hnd : ¬ p ∣ 2 ^ (i + g + i + 1) - 1)
    (hsize : 2 ^ g * p ^ k < (2 ^ (i + g + i + 1) - 1) * s) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ (i + g) * p ^ k ∣ sigma 1 (m * (2 ^ (i + g) * p ^ k)) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ k) := hpo.pow
  have hpS := sigma_prime_pow_not_dvd hp k
  have hpR : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hMo : Odd (2 ^ (i + g + i + 1) - 1) := odd_mersenne (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w + 2 ^ g * p ^ k = (2 ^ (i + g + i + 1) - 1) * s :=
    ⟨(2 ^ (i + g + i + 1) - 1) * s - 2 ^ g * p ^ k, Nat.sub_add_cancel hsize.le⟩
  have hwo : Odd w := by
    have hodd : Odd (w + 2 ^ g * p ^ k) := by rw [hw]; exact hMo.mul hs
    have hev : Even (2 ^ g * p ^ k) := by
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      exact ⟨2 ^ g' * p ^ k, by ring⟩
    exact (Nat.odd_add.1 hodd).2 hev
  have hpw : ¬ p ∣ w := by
    intro h
    have h3 : p ∣ w + 2 ^ g * p ^ k := Dvd.dvd.add h (Dvd.dvd.mul_left hpR _)
    rw [hw] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h' | h'
    · exact hnd h'
    · exact hpS (by rw [hS]; exact Dvd.dvd.mul_left h' _)
  have hcop : Nat.Coprime w (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpw).symm
  refine shift_core (t := i + g + i) (R := p ^ k) (w := w) (τ := 1) (m := 2 ^ i * w)
    (Nat.mul_pos (by positivity) hwo.pos) (by ring) hRo hwo hcop (one_dvd _) ?_
  rw [hS, one_mul]
  have e : 2 ^ i * w + 2 ^ (i + g) * p ^ k = 2 ^ i * ((2 ^ (i + g + i + 1) - 1) * s) := by
    rw [← hw]; ring
  rw [e]
  exact ⟨2 ^ d, by ring⟩

/-- Shape II (C0). `S = 2^(a+e+1) s`, `p ∤ M(2a+1)`: `m = M(2a+1) S - n`. -/
theorem odd_shape2 {a e p k s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hS : sigma 1 (p ^ k) = 2 ^ (a + e + 1) * s)
    (hnd : ¬ p ∣ 2 ^ (a + a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ k) := hpo.pow
  have hpS := sigma_prime_pow_not_dvd hp k
  have hpR : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hRS := pow_lt_sigma_prime_pow hp hk
  have hMge : 2 ^ a ≤ 2 ^ (a + a + 1) - 1 := pow_le_mersenne (by omega)
  have hle : p ^ k ≤ (2 ^ (a + a + 1) - 1) * (2 ^ (e + 1) * s) := by
    calc p ^ k ≤ sigma 1 (p ^ k) := hRS.le
      _ = 2 ^ a * (2 ^ (e + 1) * s) := by rw [hS]; ring
      _ ≤ (2 ^ (a + a + 1) - 1) * (2 ^ (e + 1) * s) := Nat.mul_le_mul_right _ hMge
  obtain ⟨w, hw⟩ : ∃ w, w + p ^ k = (2 ^ (a + a + 1) - 1) * (2 ^ (e + 1) * s) :=
    ⟨_, Nat.sub_add_cancel hle⟩
  have hwo : Odd w := by
    have hev : Even (w + p ^ k) := by
      rw [hw]; exact ⟨(2 ^ (a + a + 1) - 1) * (2 ^ e * s), by ring⟩
    rcases Nat.even_or_odd w with h | h
    · exact absurd hev (Nat.not_even_iff_odd.2 (h.add_odd hRo))
    · exact h
  have hpw : ¬ p ∣ w := by
    intro h
    have h3 : p ∣ w + p ^ k := Dvd.dvd.add h hpR
    rw [hw] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h' | h'
    · exact hnd h'
    · apply hpS
      rw [hS, show 2 ^ (a + e + 1) * s = 2 ^ a * (2 ^ (e + 1) * s) by ring]
      exact Dvd.dvd.mul_left h' _
  have hcop : Nat.Coprime w (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpw).symm
  refine shift_core (t := a + a) (R := p ^ k) (w := w) (τ := 1) (m := 2 ^ a * w)
    (Nat.mul_pos (by positivity) hwo.pos) (by ring) hRo hwo hcop (one_dvd _) ?_
  rw [hS, one_mul]
  have e' : 2 ^ a * w + 2 ^ a * p ^ k
      = 2 ^ a * ((2 ^ (a + a + 1) - 1) * (2 ^ (e + 1) * s)) := by
    rw [← hw]; ring
  rw [e']
  exact ⟨1, by ring⟩

lemma pow_odd_mod_four {p : ℕ} (hp4 : p % 4 = 3) (i : ℕ) : p ^ (2 * i + 1) % 4 = 3 := by
  have hsq : p ^ 2 % 4 = 1 := by simp [pow_two, Nat.mul_mod, hp4]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]
  norm_num

lemma pow_odd_mod_three {p : ℕ} (hp3 : p % 3 = 2) (i : ℕ) : p ^ (2 * i + 1) % 3 = 2 := by
  have hsq : p ^ 2 % 3 = 1 := by simp [pow_two, Nat.mul_mod, hp3]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp3]
  norm_num

/-- E1. `S = 2^a s`, `p ≡ 3 (mod 4)`, `p ∤ M(2a+1)`: `m = 2 M(2a+1) S - n = 2^a w`. -/
theorem odd_E1 {a p i s : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 1 ≤ a)
    (hS : sigma 1 (p ^ (2 * i + 1)) = 2 ^ a * s) (hs : Odd s)
    (hnd : ¬ p ∣ 2 ^ (a + a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * p ^ (2 * i + 1) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * i + 1))) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ (2 * i + 1)) := hpo.pow
  have hpS := sigma_prime_pow_not_dvd hp (2 * i + 1)
  have hpR : p ∣ p ^ (2 * i + 1) := dvd_pow_self p (by omega)
  have hRS := pow_lt_sigma_prime_pow hp (k := 2 * i + 1) (by omega)
  have hR4 := pow_odd_mod_four hp4 i
  have hMge : 2 ^ a ≤ 2 ^ (a + a + 1) - 1 := pow_le_mersenne (by omega)
  have hMs : ((2 ^ (a + a + 1) - 1) * s) % 2 = 1 :=
    Nat.odd_iff.1 ((odd_mersenne (by omega)).mul hs)
  have hle : p ^ (2 * i + 1) ≤ 2 * ((2 ^ (a + a + 1) - 1) * s) := by
    have h1 : 2 ^ a * s ≤ (2 ^ (a + a + 1) - 1) * s := Nat.mul_le_mul_right _ hMge
    omega
  obtain ⟨w, hw⟩ : ∃ w, w + p ^ (2 * i + 1) = 2 * ((2 ^ (a + a + 1) - 1) * s) :=
    ⟨_, Nat.sub_add_cancel hle⟩
  have hw4 : w % 4 = 3 := by omega
  have hpw : ¬ p ∣ w := by
    intro h
    have h3 : p ∣ w + p ^ (2 * i + 1) := Dvd.dvd.add h hpR
    rw [hw] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
    · rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
      · exact hnd h''
      · exact hpS (by rw [hS]; exact Dvd.dvd.mul_left h'' _)
  have hcop : Nat.Coprime w (p ^ (2 * i + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpw).symm
  refine shift_core (t := a + a) (R := p ^ (2 * i + 1)) (w := w) (τ := 4) (m := 2 ^ a * w)
    (Nat.mul_pos (by positivity) (by omega)) (by ring) hRo (Nat.odd_iff.2 (by omega)) hcop
    (four_dvd_sigma hw4) ?_
  rw [hS]
  have e' : 2 ^ a * w + 2 ^ a * p ^ (2 * i + 1)
      = 2 ^ a * (2 * ((2 ^ (a + a + 1) - 1) * s)) := by
    rw [← hw]; ring
  rw [e']
  exact ⟨2, by ring⟩

/-! ### G5: `n = 4 · 5^k`, `σ(5^k) = 4s` -/

lemma four_sigma_five_pow (k : ℕ) : 4 * sigma 1 (5 ^ k) + 1 = 5 * 5 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sigma_prime_pow_succ Nat.prime_five, pow_succ]
    omega

lemma five_pow_mod_four (k : ℕ) : 5 ^ k % 4 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma g5_core {R S s w : ℕ} (hRo : Odd R) (hS : sigma 1 R = S) (h4S : 4 * S + 1 = 5 * R)
    (hSs : S = 4 * s) (hs : s % 2 = 1) (hw : 4 * w + 1 = R) (hcop : Nat.Coprime w R) :
    ∃ m : ℕ, 0 < m ∧ m + 4 * R ∣ sigma 1 (m * (4 * R)) := by
  have hw4 : w % 4 = 3 := by omega
  refine shift_core (t := 4) (R := R) (w := w) (τ := 4) (m := 4 * w) (by omega) (by ring) hRo
    (Nat.odd_iff.2 (by omega)) hcop (four_dvd_sigma hw4) ?_
  rw [hS]
  have e : 4 * w + 4 * R = 4 * S := by omega
  rw [e]
  exact ⟨31, by norm_num; try ring⟩

lemma g5_w {R R' : ℕ} (hR : R = 5 * R') (hR4 : R % 4 = 1) :
    ∃ w, 4 * w + 1 = R ∧ w % 5 = 1 :=
  ⟨(R - 1) / 4, by omega, by omega⟩

theorem odd_G5 {i s : ℕ} (hS : sigma 1 (5 ^ (2 * i + 1)) = 2 ^ 2 * s) (hs : Odd s) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ 2 * 5 ^ (2 * i + 1) ∣ sigma 1 (m * (2 ^ 2 * 5 ^ (2 * i + 1))) := by
  have hRo : Odd (5 ^ (2 * i + 1)) := Odd.pow (by decide)
  have h4S := four_sigma_five_pow (2 * i + 1)
  obtain ⟨R', hR'⟩ : 5 ∣ 5 ^ (2 * i + 1) := dvd_pow_self 5 (by omega)
  obtain ⟨w, hw, hw5⟩ := g5_w hR' (five_pow_mod_four (2 * i + 1))
  have hcop : Nat.Coprime w (5 ^ (2 * i + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 (by omega)).symm
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [e4] at hS ⊢
  exact g5_core hRo rfl h4S hS (Nat.odd_iff.1 hs) hw hcop

/-! ### The size bound for `v = 1` -/

lemma size_aux {A T p P s : ℕ} (hA : 2 * A = T + 1) (hT : p + 1 ≤ T) (hP : 1 ≤ P)
    (hs2 : p * P + P ≤ 2 * s) : A * (p * P) < T * s := by
  have h1 : T * (p * P + P) ≤ T * (2 * s) := Nat.mul_le_mul_left T hs2
  have h3 : (p + 1) * P ≤ T * P := Nat.mul_le_mul_right P hT
  have e1 : T * (p * P + P) = T * (p * P) + T * P := by ring
  have e2 : (p + 1) * P = p * P + P := by ring
  have e3 : T * (2 * s) = 2 * (T * s) := by ring
  have e4 : 2 * (A * (p * P)) = T * (p * P) + p * P := by
    have : 2 * (A * (p * P)) = (2 * A) * (p * P) := by ring
    rw [this, hA]; ring
  omega

lemma size_v1 {a p j s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hS : sigma 1 (p ^ (j + 1)) = 2 * s) (hs : Odd s)
    (hdiv : p ∣ 2 ^ (a + 2) - 1) (hsucc : p + 1 ∣ sigma 1 (p ^ (j + 1))) :
    2 ^ a * p ^ (j + 1) < (2 ^ (a + 1) - 1) * s := by
  have hpo := hp.odd_of_ne_two hp2
  have hp4 : p % 4 = 1 := by
    obtain ⟨r, hr⟩ := hpo
    obtain ⟨c, hc⟩ := hsucc
    obtain ⟨t, ht⟩ := hs
    rw [hS] at hc
    by_contra hcon
    obtain ⟨q, hq⟩ : ∃ q, p + 1 = 4 * q := ⟨(p + 1) / 4, by omega⟩
    rw [hq] at hc
    have : 2 * s = 4 * (q * c) := by rw [hc]; ring
    omega
  have hX : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have e2 : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
  have e1 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  have hsmall : p + 3 ≤ 2 * 2 ^ a := by
    obtain ⟨c, hc⟩ := hdiv
    have hp2' := hp.two_le
    by_contra hcon
    have h3 : c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c := by omega
    rcases h3 with rfl | rfl | rfl | h3
    · omega
    · omega
    · omega
    · have := Nat.mul_le_mul_left p h3
      omega
  have hσ := sigma_prime_pow_succ' hp j
  have hge := pow_le_sigma_prime_pow hp j
  have hP : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have epow : p ^ (j + 1) = p * p ^ j := by ring
  rw [epow]
  exact size_aux (A := 2 ^ a) (T := 2 ^ (a + 1) - 1) (by omega) (by omega) hP (by omega)

/-! ### Main theorem for odd `k` -/

/-- **Every `n = 2^a p^k`, `k` odd**, has a witness unless `p ∣ 2^(2a+1) - 1` and
`2^(a+1) ∣ σ(p^k)`. -/
theorem two_pow_mul_prime_odd_pow {a p k : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : Odd k)
    (hex : ¬ (p ∣ 2 ^ (2 * a + 1) - 1 ∧ 2 ^ (a + 1) ∣ sigma 1 (p ^ k))) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  obtain ⟨i, rfl⟩ := hk
  have hk1 : 1 ≤ 2 * i + 1 := by omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRS := pow_lt_sigma_prime_pow hp hk1
  have hpS := sigma_prime_pow_not_dvd hp (2 * i + 1)
  have hS0 : sigma 1 (p ^ (2 * i + 1)) ≠ 0 := by omega
  obtain ⟨v, s, hs, hS⟩ := Nat.exists_eq_two_pow_mul_odd hS0
  have hsucc := succ_dvd_sigma_odd_pow hp i
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h
      exfalso
      rw [hS, pow_zero, one_mul] at hsucc
      exact Nat.not_even_iff_odd.2 hs (Even.trans_dvd hpo.add_one hsucc)
    · exact h
  rcases lt_trichotomy v a with hva | hva | hva
  · -- v < a
    by_cases hd : p ∣ 2 ^ (a + v + 1) - 1
    · -- A1
      obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      obtain ⟨g', rfl⟩ : ∃ g', a = v' + (g' + 2) := ⟨a - v' - 2, by omega⟩
      have hnd : ¬ p ∣ 2 ^ (v' + (g' + 2) + v' + 1) - 1 := by
        intro h
        refine not_dvd_mersenne_succ hp h ?_
        have e : v' + (g' + 2) + (v' + 1) + 1 = v' + (g' + 2) + v' + 1 + 1 := by ring
        rw [e] at hd
        exact hd
      refine odd_shape1 (i := v') (g := g' + 2) (d := 1) hp hp2 hk1 (by omega) hS hs hnd ?_
      rcases Nat.eq_zero_or_pos v' with h0 | h0
      · subst h0
        have hS' : sigma 1 (p ^ (2 * i + 1)) = 2 * s := by simpa using hS
        have hd' : p ∣ 2 ^ (g' + 2 + 2) - 1 := by
          have e : 0 + (g' + 2) + (0 + 1) + 1 = g' + 2 + 2 := by ring
          rw [e] at hd
          exact hd
        have := size_v1 (a := g' + 2) (j := 2 * i) hp hp2 (by omega) hS' hs hd' hsucc
        have e : 0 + (g' + 2) + 0 + 1 = g' + 2 + 1 := by ring
        rw [e]
        exact this
      · calc 2 ^ (g' + 2) * p ^ (2 * i + 1) < 2 ^ (g' + 2) * (2 ^ (v' + 1) * s) :=
              Nat.mul_lt_mul_of_pos_left (by rw [← hS]; exact hRS) (by positivity)
          _ = 2 ^ (g' + 2 + (v' + 1)) * s := by ring
          _ ≤ (2 ^ (v' + (g' + 2) + v' + 1) - 1) * s :=
              Nat.mul_le_mul_right _ (pow_le_mersenne (by omega))
    · -- A0
      obtain ⟨g', rfl⟩ : ∃ g', a = v + (g' + 1) := ⟨a - v - 1, by omega⟩
      refine odd_shape1 (i := v) (g := g' + 1) (d := 0) hp hp2 hk1 (by omega)
        (by rw [add_zero]; exact hS) hs hd ?_
      calc 2 ^ (g' + 1) * p ^ (2 * i + 1) < 2 ^ (g' + 1) * (2 ^ v * s) :=
            Nat.mul_lt_mul_of_pos_left (by rw [← hS]; exact hRS) (by positivity)
        _ = 2 ^ (g' + 1 + v) * s := by ring
        _ ≤ (2 ^ (v + (g' + 1) + v + 1) - 1) * s :=
            Nat.mul_le_mul_right _ (pow_le_mersenne (by omega))
  · -- v = a
    subst hva
    rcases Nat.lt_or_ge v 2 with h2 | h2
    · -- v = 1
      have hv : v = 1 := by omega
      subst hv
      have hS' : sigma 1 (p ^ (2 * i + 1)) = 2 * s := by simpa using hS
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨c, hc⟩ := hsucc
        obtain ⟨r, hr⟩ := hs
        omega
      have h3 : ¬ 3 ∣ p := fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
      have hRo : Odd (p ^ (2 * i + 1)) := hpo.pow
      have hc : Nat.Coprime (p ^ (2 * i + 1)) (sigma 1 (p ^ (2 * i + 1))) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpS)
      have hR1 : 1 < p ^ (2 * i + 1) :=
        lt_of_lt_of_le hp.one_lt
          (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega)))
      rw [pow_one]
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
      · exact two_R_mod_one hRo (by rw [Nat.pow_mod, h]; simp) hc hR1
      · exact two_R_mod_two hRo (pow_odd_mod_three h i) hS' hs hc hR1
    · by_cases hd : p ∣ 2 ^ (v + v) - 1
      · rcases Nat.lt_or_ge v 4 with h4 | h4
        · have hnd : ¬ p ∣ 2 ^ (v + v + 1) - 1 := not_dvd_mersenne_succ hp hd
          interval_cases v
          · -- v = 2 : p ∣ 15
            have h15 : p ∣ 3 * 5 := by
              have e : (2 : ℕ) ^ (2 + 2) - 1 = 3 * 5 := by norm_num
              rw [e] at hd; exact hd
            rcases (Nat.Prime.dvd_mul hp).1 h15 with h | h
            · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
              subst this
              exact odd_E1 Nat.prime_three (by norm_num) (by norm_num) hS hs hnd
            · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
              subst this
              exact odd_G5 hS hs
          · -- v = 3 : p ∣ 63
            have h63 : p ∣ 3 * (3 * 7) := by
              have e : (2 : ℕ) ^ (3 + 3) - 1 = 3 * (3 * 7) := by norm_num
              rw [e] at hd; exact hd
            have h7 : Nat.Prime 7 := by norm_num
            rcases (Nat.Prime.dvd_mul hp).1 h63 with h | h
            · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
              subst this
              exact odd_E1 Nat.prime_three (by norm_num) (by norm_num) hS hs hnd
            · rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
              · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h'
                subst this
                exact odd_E1 Nat.prime_three (by norm_num) (by norm_num) hS hs hnd
              · have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp h7).1 h'
                subst this
                exact odd_E1 h7 (by norm_num) (by norm_num) hS hs hnd
        · -- E2
          obtain ⟨u, rfl⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
          have hnd : ¬ p ∣ 2 ^ (u + 2 + u + 1) - 1 := by
            intro h
            refine not_dvd_mersenne_succ hp h ?_
            have e : u + 2 + (u + 2) = u + 2 + u + 1 + 1 := by ring
            rw [e] at hd
            exact hd
          refine odd_shape1 (i := u) (g := 2) (d := 2) hp hp2 hk1 (by omega) hS hs hnd ?_
          calc 2 ^ 2 * p ^ (2 * i + 1) < 2 ^ 2 * (2 ^ (u + 2) * s) :=
                Nat.mul_lt_mul_of_pos_left (by rw [← hS]; exact hRS) (by positivity)
            _ = 2 ^ (2 + (u + 2)) * s := by ring
            _ ≤ (2 ^ (u + 2 + u + 1) - 1) * s :=
                Nat.mul_le_mul_right _ (pow_le_mersenne (by omega))
      · -- E0
        obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
        refine odd_shape1 (i := u) (g := 1) (d := 1) hp hp2 hk1 (by omega) hS hs ?_ ?_
        · intro h
          apply hd
          have e : u + 1 + (u + 1) = u + 1 + u + 1 := by ring
          rw [e]
          exact h
        · calc 2 ^ 1 * p ^ (2 * i + 1) < 2 ^ 1 * (2 ^ (u + 1) * s) :=
                Nat.mul_lt_mul_of_pos_left (by rw [← hS]; exact hRS) (by positivity)
            _ = 2 ^ (1 + (u + 1)) * s := by ring
            _ ≤ (2 ^ (u + 1 + u + 1) - 1) * s :=
                Nat.mul_le_mul_right _ (pow_le_mersenne (by omega))
  · -- a < v : C0
    obtain ⟨e, rfl⟩ : ∃ e, v = a + e + 1 := ⟨v - a - 1, by omega⟩
    have hnd : ¬ p ∣ 2 ^ (a + a + 1) - 1 := by
      intro h
      apply hex
      refine ⟨?_, ?_⟩
      · have e' : 2 * a + 1 = a + a + 1 := by ring
        rw [e']
        exact h
      · rw [hS]
        exact ⟨2 ^ e * s, by ring⟩
    exact odd_shape2 hp hp2 hk1 hS hnd

end A248008.PP

#print axioms A248008.PP.two_pow_mul_prime_odd_pow
