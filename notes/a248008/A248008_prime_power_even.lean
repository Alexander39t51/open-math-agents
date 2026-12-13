import Boost

/-!
# A248008 for `n = 2^a p^k`, `k` even

`p` an odd prime, `R = p^k`, `S = σ(R)` (odd), `M(e) = 2^e - 1`.

* B0. `p ∤ M(a+1)`: `m = σ(n) - n` (Lemma A).
* B1. `p ∣ M(a+1)`, `a ≥ 3`, `S ≡ 1 (mod 4)`: `m = 2 M(a+2) S - n = 2w`, `w ≡ 3 (mod 4)`.
* B2. `p ∣ M(a+1)`, `a ≥ 3` odd, `S ≡ 3 (mod 4)`: `m = 6 M(a+2) S - n = 2w`, `w ≡ 11 (mod 12)`.
* B3. `p ∣ M(a+1)`, `a ≥ 4` even, `S ≡ 3 (mod 4)`: `m = 12 M(a+3) S - n = 4w`, `w ≡ 11 (mod 12)`.
* G7. `n = 4 · 7^k`: `m = 3 · 7^k - 1 = 2w`, `w ≡ 3 (mod 7)` is not a square, so `σ(w)` is even.

* G3. `n = 2 · 9^j`, `j ≥ 3` odd: `m = 9^j - 1 = 8AB`, `B = (3^j + 1)/4` is not a square.

Main statement: `two_pow_mul_prime_even_pow`, every `n = 2^a p^(2j)` except `n = 2 · 9^j`
(`even_pow_G3` gives `j` odd; `j` even is `two_pow_mul_prime_pow_four` of the older file).
-/

open ArithmeticFunction

namespace A248008.PP

/-! ### Helpers -/

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = p * sigma 1 (p ^ k) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring

lemma sigma_prime_pow_not_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) : ¬ p ∣ sigma 1 (p ^ k) := by
  cases k with
  | zero =>
    simp only [pow_zero]
    intro h
    have h1 : sigma 1 1 = 1 := by simp
    rw [h1] at h
    exact hp.one_lt.ne' (Nat.dvd_one.1 h)
  | succ k =>
    rw [sigma_prime_pow_succ hp]
    intro h
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)

lemma pow_le_sigma_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : p ^ k ≤ sigma 1 (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sigma_prime_pow_succ hp, pow_succ]
    have := Nat.mul_le_mul_left p ih
    have e : p ^ k * p = p * p ^ k := mul_comm _ _
    omega

lemma pow_lt_sigma_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    p ^ k < sigma 1 (p ^ k) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [sigma_prime_pow_succ hp, pow_succ]
  have := Nat.mul_le_mul_left p (pow_le_sigma_prime_pow hp i)
  have e : p ^ i * p = p * p ^ i := mul_comm _ _
  omega

lemma sigma_even_pow_odd {p : ℕ} (hp : p.Prime) (hpo : Odd p) (j : ℕ) :
    sigma 1 (p ^ (2 * j)) % 2 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    have hp1 : p % 2 = 1 := Nat.odd_iff.1 hpo
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (p * _), Nat.mul_mod p (sigma 1 _), hp1, ih]

lemma sigma_three_even_pow_mod_four (j : ℕ) : sigma 1 (3 ^ (2 * j)) % 4 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e, sigma_prime_pow_succ Nat.prime_three, sigma_prime_pow_succ Nat.prime_three]
    omega

/-- For an odd non-square `w`, `σ(w)` is even. -/
theorem two_dvd_sigma_of_not_sq {w : ℕ} (hw : Odd w) (hns : ∀ d : ℕ, d * d ≠ w) :
    2 ∣ sigma 1 w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hns 0 rfl
  have key : ∀ d ∈ w.divisors, ((d : ℕ) : ZMod 2) = 1 := by
    intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    obtain ⟨r, rfl⟩ := Odd.of_dvd_nat hw hdw
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2]
    ring
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => w / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    have hmem : w / d ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdw, hw0⟩
    rw [key d hd, key (w / d) hmem]
    decide
  · intro d hd _ he
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    have h := Nat.mul_div_cancel' hdw
    rw [he] at h
    exact hns d h
  · intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdw, hw0⟩
  · intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    exact Nat.div_div_self hdw hw0

/-- Core certificate: `m n = 2^t R w` with `R`, `w` odd and coprime, `τ ∣ σ(w)` and
`m + n ∣ τ (2^(t+1) - 1) σ(R)`. -/
lemma shift_core {t R w τ m n : ℕ} (hmpos : 0 < m) (hm : m * n = 2 ^ t * R * w) (hR : Odd R)
    (hw : Odd w) (hc : Nat.Coprime w R) (hτ : τ ∣ sigma 1 w)
    (hd : m + n ∣ τ * ((2 ^ (t + 1) - 1) * sigma 1 R)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨m, hmpos, ?_⟩
  have c1 : Nat.Coprime (2 ^ t) R := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hR)
  have c2 : Nat.Coprime (2 ^ t * R) w :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hw)) hc.symm
  rw [hm, isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime c1, sigma_two_pow']
  refine hd.trans ?_
  rw [mul_comm τ]
  exact Nat.mul_dvd_mul_left _ hτ

lemma not_dvd_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ p ∣ 1 := fun h =>
  hp.one_lt.ne' (Nat.dvd_one.1 h)

/-- `p ∣ 2^e - 1` and `p ∣ 2^(e+1) - 1` is impossible. -/
lemma not_dvd_mersenne_succ {p e : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ e - 1) :
    ¬ p ∣ 2 ^ (e + 1) - 1 := by
  intro h'
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
  have e2 : 2 ^ (e + 1) - 1 - 2 * (2 ^ e - 1) = 1 := by omega
  have := Nat.dvd_sub h' (h.mul_left 2)
  rw [e2] at this
  exact not_dvd_one_of_prime hp this

/-- `p ∣ 2^e - 1` and `p ∣ 2^(e+2) - 1` forces `p = 3`. -/
lemma not_dvd_mersenne_add_two {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h : p ∣ 2 ^ e - 1) :
    ¬ p ∣ 2 ^ (e + 2) - 1 := by
  intro h'
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : 2 ^ (e + 2) = 4 * 2 ^ e := by ring
  have e2 : 2 ^ (e + 2) - 1 - 4 * (2 ^ e - 1) = 3 := by omega
  have := Nat.dvd_sub h' (h.mul_left 4)
  rw [e2] at this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)

lemma even_pow_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (j : ℕ) : p ^ (2 * j) % 3 = 1 := by
  have h3 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  have hsq : p ^ 2 % 3 = 1 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h <;> simp [pow_two, Nat.mul_mod, h]
  rw [pow_mul, Nat.pow_mod, hsq, one_pow]
  norm_num

lemma two_pow_even_mod_three (c : ℕ) : 2 ^ (2 * c) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

/-! ### The cases -/

/-- B0: `p ∤ 2^(a+1) - 1`. -/
theorem even_pow_B0 {a p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (h : ¬ p ∣ 2 ^ (a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * j) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * j))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ (2 * j)) := hpo.pow
  have hSo := sigma_even_pow_odd hp hpo j
  have hRS := pow_lt_sigma_prime_pow hp (k := 2 * j) (by omega)
  have hpS := sigma_prime_pow_not_dvd hp (2 * j)
  have c1 : Nat.Coprime (2 ^ a) (p ^ (2 * j)) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hRo)
  have hσ : sigma 1 (2 ^ a * p ^ (2 * j)) = (2 ^ (a + 1) - 1) * sigma 1 (p ^ (2 * j)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c1, sigma_two_pow']
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e1 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  have hMo : Odd (2 ^ (a + 1) - 1) := ⟨2 ^ a - 1, by omega⟩
  have hDo : Odd ((2 ^ (a + 1) - 1) * sigma 1 (p ^ (2 * j))) := hMo.mul (Nat.odd_iff.2 hSo)
  have hpD : ¬ p ∣ (2 ^ (a + 1) - 1) * sigma 1 (p ^ (2 * j)) := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h' | h'
    · exact h h'
    · exact hpS h'
  refine a248008_lemmaA_boost (τ := 1) (D := (2 ^ (a + 1) - 1) * sigma 1 (p ^ (2 * j))) ?_ ?_
    (one_dvd _) ?_
  · have h2 : 2 ^ a * p ^ (2 * j) < 2 ^ a * sigma 1 (p ^ (2 * j)) :=
      Nat.mul_lt_mul_of_pos_left hRS (by omega)
    have h3 : 2 ^ a * sigma 1 (p ^ (2 * j)) ≤ (2 ^ (a + 1) - 1) * sigma 1 (p ^ (2 * j)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hDo))
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpD).symm)
  · rw [hσ, one_mul]

/-- B1: `a = b + 3`, `p ∣ 2^(a+1) - 1`, `S ≡ 1 (mod 4)`. -/
theorem even_pow_B1 {b p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j)
    (hdiv : p ∣ 2 ^ (b + 4) - 1) (hS : sigma 1 (p ^ (2 * j)) % 4 = 1) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ (b + 3) * p ^ (2 * j) ∣ sigma 1 (m * (2 ^ (b + 3) * p ^ (2 * j))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ (2 * j)) := hpo.pow
  have hRS := (pow_lt_sigma_prime_pow hp (k := 2 * j) (by omega)).le
  have hpS := sigma_prime_pow_not_dvd hp (2 * j)
  have hpR : p ∣ p ^ (2 * j) := dvd_pow_self p (by omega)
  generalize hRdef : p ^ (2 * j) = R at *
  generalize hSdef : sigma 1 R = S at *
  have hX : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h1 : 2 ^ b * R ≤ 2 ^ b * S := Nat.mul_le_mul_left _ hRS
  have h2 : S ≤ 2 ^ b * S := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w + 4 * (2 ^ b * R) = 32 * (2 ^ b * S) - S :=
    ⟨32 * (2 ^ b * S) - S - 4 * (2 ^ b * R), Nat.sub_add_cancel (by omega)⟩
  have hw4 : w % 4 = 3 := by omega
  have e3 : 2 ^ (b + 3) * R = 8 * (2 ^ b * R) := by ring
  have e5 : (2 ^ (b + 4 + 1) - 1) * S = 32 * (2 ^ b * S) - S := by
    rw [Nat.sub_mul, one_mul]; congr 1; ring
  have hpw : ¬ p ∣ w := by
    intro hpw
    have h3 : p ∣ w + 4 * (2 ^ b * R) :=
      Dvd.dvd.add hpw (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpR _) _)
    rw [hw, ← e5] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h' | h'
    · exact not_dvd_mersenne_succ hp hdiv h'
    · exact hpS h'
  have hcop : Nat.Coprime w R := by
    rw [← hRdef]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpw).symm
  refine shift_core (t := b + 4) (R := R) (w := w) (τ := 4) (m := 2 * w) (by omega) (by ring) hRo
    (Nat.odd_iff.2 (by omega)) hcop (four_dvd_sigma hw4) ?_
  · rw [hSdef, e5, e3]
    exact ⟨2, by omega⟩

/-- B2: `a = b + 3`, `b` even, `p ∣ 2^(a+1) - 1`, `S ≡ 3 (mod 4)`, `p ≠ 3`. -/
theorem even_pow_B2 {c p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hj : 1 ≤ j)
    (hdiv : p ∣ 2 ^ (2 * c + 4) - 1) (hS : sigma 1 (p ^ (2 * j)) % 4 = 3) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ (2 * c + 3) * p ^ (2 * j) ∣ sigma 1 (m * (2 ^ (2 * c + 3) * p ^ (2 * j))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ (2 * j)) := hpo.pow
  have hRS := (pow_lt_sigma_prime_pow hp (k := 2 * j) (by omega)).le
  have hpS := sigma_prime_pow_not_dvd hp (2 * j)
  have hpR : p ∣ p ^ (2 * j) := dvd_pow_self p (by omega)
  have hR3 := even_pow_mod_three hp hp3 j
  have hX3 := two_pow_even_mod_three c
  generalize hRdef : p ^ (2 * j) = R at *
  generalize hSdef : sigma 1 R = S at *
  generalize hbdef : 2 * c = b at *
  have hXR3 : 2 ^ b * R % 3 = 1 := by rw [Nat.mul_mod, hX3, hR3]
  have hX : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h1 : 2 ^ b * R ≤ 2 ^ b * S := Nat.mul_le_mul_left _ hRS
  have h2 : S ≤ 2 ^ b * S := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w + 4 * (2 ^ b * R) = 3 * (32 * (2 ^ b * S) - S) :=
    ⟨3 * (32 * (2 ^ b * S) - S) - 4 * (2 ^ b * R), Nat.sub_add_cancel (by omega)⟩
  have hw12 : w % 12 = 11 := by omega
  have e3 : 2 ^ (b + 3) * R = 8 * (2 ^ b * R) := by ring
  have e5 : (2 ^ (b + 4 + 1) - 1) * S = 32 * (2 ^ b * S) - S := by
    rw [Nat.sub_mul, one_mul]; congr 1; ring
  have hpw : ¬ p ∣ w := by
    intro hpw
    have h3 : p ∣ w + 4 * (2 ^ b * R) :=
      Dvd.dvd.add hpw (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpR _) _)
    rw [hw, ← e5] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h' | h'
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h')
    · rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
      · exact not_dvd_mersenne_succ hp hdiv h''
      · exact hpS h''
  have hcop : Nat.Coprime w R := by
    rw [← hRdef]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpw).symm
  refine shift_core (t := b + 4) (R := R) (w := w) (τ := 12) (m := 2 * w) (by omega) (by ring) hRo
    (Nat.odd_iff.2 (by omega)) hcop (twelve_dvd_sigma hw12) ?_
  · rw [hSdef, e5, e3]
    exact ⟨2, by omega⟩

/-- B3: `a = b + 4`, `b` even, `p ∣ 2^(a+1) - 1`, `S ≡ 3 (mod 4)`, `p ≠ 3`. -/
theorem even_pow_B3 {c p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hj : 1 ≤ j)
    (hdiv : p ∣ 2 ^ (2 * c + 5) - 1) (hS : sigma 1 (p ^ (2 * j)) % 4 = 3) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ (2 * c + 4) * p ^ (2 * j) ∣ sigma 1 (m * (2 ^ (2 * c + 4) * p ^ (2 * j))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hRo : Odd (p ^ (2 * j)) := hpo.pow
  have hRS := (pow_lt_sigma_prime_pow hp (k := 2 * j) (by omega)).le
  have hpS := sigma_prime_pow_not_dvd hp (2 * j)
  have hpR : p ∣ p ^ (2 * j) := dvd_pow_self p (by omega)
  have hR3 := even_pow_mod_three hp hp3 j
  have hX3 := two_pow_even_mod_three c
  generalize hRdef : p ^ (2 * j) = R at *
  generalize hSdef : sigma 1 R = S at *
  generalize hbdef : 2 * c = b at *
  have hXR3 : 2 ^ b * R % 3 = 1 := by rw [Nat.mul_mod, hX3, hR3]
  have hX : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h1 : 2 ^ b * R ≤ 2 ^ b * S := Nat.mul_le_mul_left _ hRS
  have h2 : S ≤ 2 ^ b * S := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w + 4 * (2 ^ b * R) = 3 * (128 * (2 ^ b * S) - S) :=
    ⟨3 * (128 * (2 ^ b * S) - S) - 4 * (2 ^ b * R), Nat.sub_add_cancel (by omega)⟩
  have hw12 : w % 12 = 11 := by omega
  have e3 : 2 ^ (b + 4) * R = 16 * (2 ^ b * R) := by ring
  have e5 : (2 ^ (b + 6 + 1) - 1) * S = 128 * (2 ^ b * S) - S := by
    rw [Nat.sub_mul, one_mul]; congr 1; ring
  have hpw : ¬ p ∣ w := by
    intro hpw
    have h3 : p ∣ w + 4 * (2 ^ b * R) :=
      Dvd.dvd.add hpw (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpR _) _)
    rw [hw, ← e5] at h3
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h' | h'
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h')
    · rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
      · exact not_dvd_mersenne_add_two hp hp3 hdiv h''
      · exact hpS h''
  have hcop : Nat.Coprime w R := by
    rw [← hRdef]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpw).symm
  refine shift_core (t := b + 6) (R := R) (w := w) (τ := 12) (m := 4 * w) (by omega) (by ring) hRo
    (Nat.odd_iff.2 (by omega)) hcop (twelve_dvd_sigma hw12) ?_
  · rw [hSdef, e5, e3]
    exact ⟨1, by omega⟩

/-- `6 σ(7^k) + 1 = 7^(k+1)`. -/
lemma six_sigma_seven_pow (k : ℕ) : 6 * sigma 1 (7 ^ k) + 1 = 7 * 7 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sigma_prime_pow_succ (by norm_num : Nat.Prime 7), pow_succ]
    omega

lemma seven_even_pow_mod_four (j : ℕ) : 7 ^ (2 * j) % 4 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

lemma sq_mod_seven_ne_three (d : ℕ) : d * d % 7 ≠ 3 := by
  have h : d % 7 < 7 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mul_mod]
  interval_cases d % 7 <;> norm_num

lemma g7_core {R S w : ℕ} (hRo : Odd R) (hS : sigma 1 R = S) (h6 : 6 * S + 1 = 7 * R)
    (hw : 2 * w + 1 = 3 * R) (hwo : w % 2 = 1) (hcop : Nat.Coprime w R) (hτ : 2 ∣ sigma 1 w) :
    ∃ m : ℕ, 0 < m ∧ m + 4 * R ∣ sigma 1 (m * (4 * R)) := by
  refine shift_core (t := 3) (R := R) (w := w) (τ := 2) (m := 2 * w) (by omega) (by ring) hRo
    (Nat.odd_iff.2 hwo) hcop hτ ?_
  rw [hS]
  have e : 2 * w + 4 * R = 6 * S := by omega
  rw [e]
  exact ⟨5, by norm_num; ring⟩

lemma g7_w {R R' : ℕ} (hR : R = 7 * R') (hR4 : R % 4 = 1) :
    ∃ w, 2 * w + 1 = 3 * R ∧ w % 7 = 3 ∧ w % 2 = 1 :=
  ⟨(3 * R - 1) / 2, by omega, by omega, by omega⟩

/-- G7: every `n = 4 · 7^(2j)`. -/
theorem even_pow_G7 {j : ℕ} (hj : 1 ≤ j) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ 2 * 7 ^ (2 * j) ∣ sigma 1 (m * (2 ^ 2 * 7 ^ (2 * j))) := by
  have h7 : Nat.Prime 7 := by norm_num
  have hRo : Odd (7 ^ (2 * j)) := Odd.pow (by decide)
  have hS := six_sigma_seven_pow (2 * j)
  obtain ⟨R', hR'⟩ : 7 ∣ 7 ^ (2 * j) := dvd_pow_self 7 (by omega)
  obtain ⟨w, hw, hw7, hwo⟩ := g7_w hR' (seven_even_pow_mod_four j)
  have hns : ∀ d : ℕ, d * d ≠ w := by
    intro d hd
    have := sq_mod_seven_ne_three d
    rw [hd] at this
    exact this hw7
  have hcop : Nat.Coprime w (7 ^ (2 * j)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd h7).2 (by omega)).symm
  have e4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [e4]
  exact g7_core hRo rfl hS hw hwo hcop (two_dvd_sigma_of_not_sq (Nat.odd_iff.2 hwo) hns)

/-! ### G3: `n = 2 · 9^j`, `j` odd -/

lemma two_sigma_three_pow (k : ℕ) : 2 * sigma 1 (3 ^ k) + 1 = 3 * 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sigma_prime_pow_succ Nat.prime_three, pow_succ]
    omega

/-- `(2c+1)(2c+3)` is not a power `3^j` with `j ≥ 2`. -/
lemma consecutive_odd_ne_three_pow {c j : ℕ} (hj : 2 ≤ j) : (2 * c + 1) * (2 * c + 3) ≠ 3 ^ j := by
  intro h
  have h9 : 3 ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro _ h)
  obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro_left _ h)
  cases u with
  | zero =>
    have hc : c = 0 := by simp at hu; exact hu
    subst hc
    norm_num at h h9
    omega
  | succ u =>
    cases v with
    | zero => simp at hv
    | succ v =>
      rw [pow_succ] at hu hv
      omega

lemma g3_core {q R S : ℕ} (hR : R = (8 * q + 3) ^ 2) (hS : sigma 1 R = S)
    (h2S : 2 * S + 1 = 3 * R) (hcop : Nat.Coprime ((4 * q + 1) * (2 * q + 1)) R)
    (hB : ∀ d : ℕ, d * d ≠ 2 * q + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * R ∣ sigma 1 (m * (2 * R)) := by
  have hRo : Odd R := by rw [hR]; exact Odd.pow ⟨4 * q + 1, by ring⟩
  have hAo : Odd (4 * q + 1) := ⟨2 * q, by ring⟩
  have hBo : Odd (2 * q + 1) := ⟨q, rfl⟩
  have hAB : Nat.Coprime (4 * q + 1) (2 * q + 1) := by
    have h1 := Nat.gcd_dvd_left (4 * q + 1) (2 * q + 1)
    have h2 := Nat.gcd_dvd_right (4 * q + 1) (2 * q + 1)
    have h3 := Nat.dvd_sub (h2.mul_left 2) h1
    have e : 2 * (2 * q + 1) - (4 * q + 1) = 1 := by omega
    rw [e] at h3
    exact Nat.dvd_one.1 h3
  have hτ : 2 ∣ sigma 1 ((4 * q + 1) * (2 * q + 1)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hAB]
    exact Dvd.dvd.mul_left (two_dvd_sigma_of_not_sq hBo hB) _
  have e8 : 8 * ((4 * q + 1) * (2 * q + 1)) + 1 = R := by rw [hR]; ring
  refine shift_core (t := 4) (R := R) (w := (4 * q + 1) * (2 * q + 1)) (τ := 2)
    (m := 8 * ((4 * q + 1) * (2 * q + 1))) ?_ (by ring) hRo (hAo.mul hBo) hcop hτ ?_
  · have := Nat.mul_pos (show 0 < 4 * q + 1 by omega) (show 0 < 2 * q + 1 by omega)
    omega
  · rw [hS]
    have e : 8 * ((4 * q + 1) * (2 * q + 1)) + 2 * R = 2 * S := by omega
    rw [e]
    exact ⟨31, by norm_num; ring⟩

lemma three_odd_pow_mod_eight (i : ℕ) : 3 ^ (2 * i + 1) % 8 = 3 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma g3_nonsq {q c j : ℕ} (hj : 2 ≤ j) (hx : 3 ^ j = 8 * q + 3) :
    (c + 1) * (c + 1) ≠ 2 * q + 1 := by
  intro hd
  have e : (2 * c + 1) * (2 * c + 3) + 1 = 4 * ((c + 1) * (c + 1)) := by ring
  exact consecutive_odd_ne_three_pow (c := c) hj (by omega)

/-- G3: every `n = 2 · 3^(2j)` with `j` odd, `j ≥ 3`. -/
theorem even_pow_G3 {i : ℕ} (hi : 1 ≤ i) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ 1 * 3 ^ (2 * (2 * i + 1)) ∣ sigma 1 (m * (2 ^ 1 * 3 ^ (2 * (2 * i + 1)))) := by
  have hx8 := three_odd_pow_mod_eight i
  obtain ⟨q, hq⟩ : ∃ q, 3 ^ (2 * i + 1) = 8 * q + 3 := ⟨3 ^ (2 * i + 1) / 8, by omega⟩
  have hR : 3 ^ (2 * (2 * i + 1)) = (8 * q + 3) ^ 2 := by rw [← hq, ← pow_mul, mul_comm]
  have h2S := two_sigma_three_pow (2 * (2 * i + 1))
  have hB : ∀ d : ℕ, d * d ≠ 2 * q + 1 := by
    intro d
    cases d with
    | zero => omega
    | succ c => exact g3_nonsq (j := 2 * i + 1) (by omega) hq
  have e8 : 8 * ((4 * q + 1) * (2 * q + 1)) + 1 = (8 * q + 3) ^ 2 := by ring
  have h3 : ¬ 3 ∣ (4 * q + 1) * (2 * q + 1) := by
    rintro ⟨r, hr⟩
    have h33 : 3 ∣ (8 * q + 3) ^ 2 := by
      rw [← hq]; exact Dvd.dvd.pow (dvd_pow_self 3 (by omega)) (by norm_num)
    obtain ⟨r', hr'⟩ := h33
    omega
  have hcop : Nat.Coprime ((4 * q + 1) * (2 * q + 1)) (3 ^ (2 * (2 * i + 1))) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
  rw [pow_one]
  exact g3_core hR rfl h2S hcop hB

/-- **Every `n = 2^a p^(2j)`** (`p` an odd prime, `a, j ≥ 1`) has a witness, except possibly
`n = 2 · 9^j`. -/
theorem two_pow_mul_prime_even_pow {a p j : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hex : ¬ (a = 1 ∧ p = 3)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * j) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * j))) := by
  by_cases h : p ∣ 2 ^ (a + 1) - 1
  · have hpo : Odd p := hp.odd_of_ne_two hp2
    have hSo := sigma_even_pow_odd hp hpo j
    rcases Nat.lt_or_ge a 3 with ha3 | ha3
    · interval_cases a
      · -- a = 1: p ∣ 3
        exact absurd ⟨rfl, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by simpa using h)⟩ hex
      · -- a = 2: p ∣ 7
        have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (by simpa using h)
        subst this
        exact even_pow_G7 hj
    · rcases Nat.mod_two_eq_zero_or_one (sigma 1 (p ^ (2 * j)) / 2) with hq | hq
      · -- S ≡ 1 (mod 4)
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
        exact even_pow_B1 hp hp2 hj h (by omega)
      · have hS3 : sigma 1 (p ^ (2 * j)) % 4 = 3 := by omega
        have hp3 : p ≠ 3 := by
          rintro rfl
          have := sigma_three_even_pow_mod_four j
          omega
        rcases Nat.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
        · obtain ⟨c', rfl⟩ : ∃ c', a = 2 * c' + 4 := ⟨c - 2, by omega⟩
          exact even_pow_B3 hp hp2 hp3 hj h hS3
        · obtain ⟨c', rfl⟩ : ∃ c', a = 2 * c' + 3 := ⟨c - 1, by omega⟩
          exact even_pow_B2 hp hp2 hp3 hj h hS3
  · exact even_pow_B0 hp hp2 hj h

end A248008.PP

#print axioms A248008.PP.two_pow_mul_prime_even_pow
