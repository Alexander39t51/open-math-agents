import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A248008: the "mod 24 boost"

For `w ≡ -1 (mod N)` with `N ∈ {3, 4, 8, 24}` one has `N ∣ σ(w)`, whatever the factorisation of `w`
(pair the divisors `d ↔ w/d`).  So a witness certificate `m + n ∣ σ(U)` (`U` a unitary divisor of
`m n`) can be relaxed to `m + n ∣ N · σ(U)` when the cofactor `m n / U` is `≡ -1 (mod N)`.
No primality of any auxiliary number is needed.
-/

open ArithmeticFunction

namespace A248008

/-- Divisor pairing: if `x y ≡ -1` forces `x + y ≡ 0` in `ZMod N`, and `-1` is not a square
mod `N`, then `N ∣ σ(w)` for every `w ≡ -1 (mod N)`. -/
theorem sigma_dvd_of_pairing {N : ℕ} (h1 : ∀ x y : ZMod N, x * y + 1 = 0 → x + y = 0)
    (h2 : ∀ x : ZMod N, x * x + 1 ≠ 0) {w : ℕ} (hw : N ∣ w + 1) : N ∣ sigma 1 w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h := h2 0
    have : ((0 + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hw
    apply h; simpa using this
  have hwz : ((w : ℕ) : ZMod N) + 1 = 0 := by
    have : ((w + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hw
    simpa using this
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply, Nat.cast_sum]
  have key : ∀ d ∈ w.divisors, ((d : ℕ) : ZMod N) * ((w / d : ℕ) : ZMod N) + 1 = 0 := by
    intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdw]; exact hwz
  refine Finset.sum_involution (fun d _ => w / d) ?_ ?_ ?_ ?_
  · intro d hd; exact h1 _ _ (key d hd)
  · intro d hd _ he
    have := key d hd
    rw [he] at this
    exact h2 _ this
  · intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdw, hw0⟩
  · intro d hd
    have hdw : d ∣ w := (Nat.mem_divisors.1 hd).1
    exact Nat.div_div_self hdw hw0

theorem three_dvd_sigma {w : ℕ} (hw : w % 3 = 2) : 3 ∣ sigma 1 w :=
  sigma_dvd_of_pairing (N := 3) (by decide) (by decide) (by omega)

theorem four_dvd_sigma {w : ℕ} (hw : w % 4 = 3) : 4 ∣ sigma 1 w :=
  sigma_dvd_of_pairing (N := 4) (by decide) (by decide) (by omega)

theorem eight_dvd_sigma {w : ℕ} (hw : w % 8 = 7) : 8 ∣ sigma 1 w :=
  sigma_dvd_of_pairing (N := 8) (by decide) (by decide) (by omega)

theorem twentyfour_dvd_sigma {w : ℕ} (hw : w % 24 = 23) : 24 ∣ sigma 1 w :=
  sigma_dvd_of_pairing (N := 24) (by decide) (by decide) (by omega)

theorem twelve_dvd_sigma {w : ℕ} (hw : w % 12 = 11) : 12 ∣ sigma 1 w :=
  sigma_dvd_of_pairing (N := 12) (by decide) (by decide) (by omega)

theorem six_dvd_sigma {w : ℕ} (hw : w % 6 = 5) : 6 ∣ sigma 1 w :=
  sigma_dvd_of_pairing (N := 6) (by decide) (by decide) (by omega)

/-- **Boosted unitary certificate.** If `U` is a unitary divisor of `m n`, the cofactor
`w = m n / U` satisfies `τ ∣ σ(w)`, and `m + n ∣ τ · σ(U)`, then `m` is a witness for `n`. -/
theorem a248008_unitary_boost {m n U τ : ℕ} (hU : U ∣ m * n) (hc : Nat.Coprime U (m * n / U))
    (hτ : τ ∣ sigma 1 (m * n / U)) (hd : m + n ∣ τ * sigma 1 U) : m + n ∣ sigma 1 (m * n) := by
  have e : m * n = U * (m * n / U) := (Nat.mul_div_cancel' hU).symm
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc, mul_comm]
  exact hd.trans (Nat.mul_dvd_mul_right hτ _)

/-- **Lemma A⁺.** A divisor `D > n` of `τ · σ(n)` coprime to `n`, with `τ ∣ σ(D - n)`, gives the
witness `m = D - n`. With `τ = 1` this is Lemma A; `τ ∈ {3, 4, 6, 8, 12, 24}` is available as soon as
`D - n ≡ -1 (mod τ)`. -/
theorem a248008_lemmaA_boost {n D τ : ℕ} (hD : n < D) (hc : Nat.Coprime D n)
    (hτ : τ ∣ sigma 1 (D - n)) (hd : D ∣ τ * sigma 1 n) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨D - n, by omega, ?_⟩
  have hm : Nat.Coprime (D - n) n := by
    rw [← Nat.coprime_add_self_left, Nat.sub_add_cancel hD.le]; exact hc
  rw [isMultiplicative_sigma.map_mul_of_coprime hm, Nat.sub_add_cancel hD.le]
  exact hd.trans (Nat.mul_dvd_mul_right hτ _)

/-- **Supported certificate.** If `k w + n = σ(n k)` with `w` coprime to `n k`, then `m = k w`
is a witness.  (All merge constructions, Lemma A and Lemma D included, are of this shape with
`k` a product of primes dividing `n`.) -/
theorem a248008_supported {n k w : ℕ} (hk : 0 < k) (hw : 0 < w) (hc : Nat.Coprime w (n * k))
    (h : sigma 1 (n * k) = k * w + n) : ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨k * w, Nat.mul_pos hk hw, ?_⟩
  have e : k * w * n = w * (n * k) := by ring
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc, h]
  exact dvd_mul_left _ _

/-- Boosted supported certificate: `k w + n ∣ τ · σ(n k)` and `τ ∣ σ(w)` suffice. -/
theorem a248008_supported_boost {n k w τ : ℕ} (hk : 0 < k) (hw : 0 < w)
    (hc : Nat.Coprime w (n * k)) (hτ : τ ∣ sigma 1 w) (h : k * w + n ∣ τ * sigma 1 (n * k)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨k * w, Nat.mul_pos hk hw, ?_⟩
  have e : k * w * n = w * (n * k) := by ring
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc]
  exact h.trans (Nat.mul_dvd_mul_right hτ _)

/-- **No free large prime.** If `m = t P` is a witness for `n` with `P` a prime not dividing `t n`
and `P ≥ σ(t n) (t + n)`, then `t = n` and `n ∣ σ(n²)`.  So a prime taken from an arithmetic
progression (Dirichlet) can only ever give the family `m = n P`, which needs `n ∣ σ(n²)`:
apart from that, every witness is "sporadic" in its large prime factors. -/
theorem large_prime_witness {n t P : ℕ} (hn : 0 < n) (ht : 0 < t) (hP : P.Prime)
    (hPtn : ¬ P ∣ t * n) (hbig : sigma 1 (t * n) * (t + n) ≤ P)
    (h : t * P + n ∣ sigma 1 (t * P * n)) : t = n ∧ n ∣ sigma 1 (n * n) := by
  have hcop : Nat.Coprime P (t * n) := (hP.coprime_iff_not_dvd).2 hPtn
  have e : t * P * n = P * (t * n) := by ring
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply, hP.sum_divisors] at h
  set S := sigma 1 (t * n) with hS
  have hP1 : 1 ≤ P := hP.pos
  have hlt : S * (t + n) < t * P + n := by
    have : P ≤ t * P := Nat.le_mul_of_pos_left P ht
    omega
  have key : ∀ x : ℕ, 0 < x → x < t + n → t * P + n ∣ x * S → False := by
    intro x hx0 hx hd
    have hS0 : 0 < S := by
      rw [hS, sigma_one_apply]
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨t * n, Nat.mem_divisors_self _ (Nat.mul_pos ht hn).ne', Nat.mul_pos ht hn⟩
    have hle := Nat.le_of_dvd (Nat.mul_pos hx0 hS0) hd
    have : x * S < S * (t + n) := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hx hS0
    omega
  rcases lt_trichotomy t n with hlt' | heq | hgt
  · exfalso
    have hsum : (n - t) * S + t * ((P + 1) * S) = S * (t * P + n) := by
      zify [hlt'.le]; ring
    have h2 : t * P + n ∣ t * ((P + 1) * S) := h.mul_left t
    have h3 : t * P + n ∣ (n - t) * S :=
      (Nat.dvd_add_left h2).1 (hsum ▸ dvd_mul_left _ _)
    exact key (n - t) (by omega) (by omega) h3
  · subst heq
    refine ⟨rfl, ?_⟩
    have h' : t * (P + 1) ∣ sigma 1 (t * t) * (P + 1) := by
      have : t * (P + 1) = t * P + t := by ring
      rw [this, mul_comm (sigma 1 (t * t))]; exact h
    exact Nat.dvd_of_mul_dvd_mul_right (by omega) h'
  · exfalso
    have hsum : (t - n) * S + S * (t * P + n) = t * ((P + 1) * S) := by
      zify [hgt.le]; ring
    have h2 : t * P + n ∣ t * ((P + 1) * S) := h.mul_left t
    have h3 : t * P + n ∣ (t - n) * S :=
      (Nat.dvd_add_left (dvd_mul_left _ _)).1 (hsum ▸ h2)
    exact key (t - n) (by omega) (by omega) h3

/-! ## The Mersenne family `n = 2^a (2^(2a+1) - 1)`

This is the only case of `n = 2^a p` left open before (for Mersenne exponents above 127).
Here are uniform witnesses that use no auxiliary prime. -/

lemma sigma_two_pow' (k : ℕ) : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]; simp

/-- General scheme: `m = 2^(a+e) R w` with `2^e R w + M ∣ τ σ(R) (2^(2a+e+1) - 1)`, `τ ∣ σ(w)`. -/
theorem mersenne_scheme {a e R w τ : ℕ} (hM : (2 ^ (2 * a + 1) - 1).Prime) (hR0 : 0 < R)
    (hR : Nat.Coprime R (2 * (2 ^ (2 * a + 1) - 1))) (hwodd : Odd w)
    (hwM : Nat.Coprime w (2 ^ (2 * a + 1) - 1)) (hwR : Nat.Coprime w R)
    (hτ : τ ∣ sigma 1 w)
    (hO : 2 ^ e * R * w + (2 ^ (2 * a + 1) - 1) ∣
      τ * (sigma 1 R * (2 ^ e * 2 ^ (2 * a + 1) - 1))) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  have hXpos : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
  have hXeven : 2 ^ (2 * a + 1) = 2 * 2 ^ (2 * a) := by ring
  set X := 2 ^ (2 * a + 1) with hX
  set M := X - 1 with hMdef
  have hModd : Odd M := by
    rw [Nat.odd_iff]; omega
  have hw0 : 0 < w := hwodd.pos
  refine ⟨2 ^ (a + e) * R * w, by positivity, ?_⟩
  have hR2 : Nat.Coprime R 2 := Nat.Coprime.coprime_mul_right_right hR
  have hRM : Nat.Coprime R M := Nat.Coprime.coprime_mul_left_right hR
  have c2 : Nat.Coprime (2 ^ (2 * a + e)) (R * M) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right hR2.symm (Nat.coprime_two_left.2 hModd))
  have c1 : Nat.Coprime (2 ^ (2 * a + e) * (R * M)) w :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hwodd))
      (Nat.Coprime.mul_left hwR.symm hwM.symm)
  have e1 : 2 ^ (a + e) * R * w * (2 ^ a * M) = 2 ^ (2 * a + e) * (R * M) * w := by
    rw [show 2 * a + e = a + e + a by omega, pow_add (2 : ℕ) (a + e) a]; ring
  have e2 : 2 ^ (a + e) * R * w + 2 ^ a * M = 2 ^ a * (2 ^ e * R * w + M) := by
    rw [pow_add]; ring
  have hsM : sigma 1 M = X := by
    rw [sigma_one_apply, hM.sum_divisors]; omega
  have hs2 : sigma 1 (2 ^ (2 * a + e)) = 2 ^ e * X - 1 := by
    rw [sigma_two_pow', hX]; congr 1; ring
  rw [e1, e2, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2,
    isMultiplicative_sigma.map_mul_of_coprime hRM, hsM, hs2]
  have h2 : 2 ^ a ∣ X := by rw [hX]; exact pow_dvd_pow 2 (by omega)
  have h3 : 2 ^ e * R * w + M ∣ sigma 1 w * (sigma 1 R * (2 ^ e * X - 1)) :=
    hO.trans (Nat.mul_dvd_mul_right hτ _)
  exact (Nat.mul_dvd_mul h2 h3).trans (dvd_of_eq (by ring))

lemma two_pow_odd_mod_three (a : ℕ) : 2 ^ (2 * a + 1) % 3 = 2 := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    omega

lemma mersenne_aux0 {X w : ℕ} (hX : 32 ≤ X) (hp : (X - 1).Prime) (hw : 28 * w = 5 * X + 4) :
    Nat.Coprime w (X - 1) := by
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_).symm
  intro hd
  obtain ⟨k, hk⟩ := hd
  have e : 28 * w = 5 * (X - 1) + 9 := by omega
  have h9 : X - 1 ∣ 9 := by
    refine (Nat.dvd_add_right (Dvd.intro_left 5 rfl : X - 1 ∣ 5 * (X - 1))).1 ?_
    rw [← e, hk]; exact Dvd.intro (28 * k) (by ring)
  have hle : X - 1 ≤ 9 := Nat.le_of_dvd (by norm_num) h9
  omega

/-- **Mersenne family, `a ≡ 0 (mod 3)`** (exponent `2a+1 ≡ 1 mod 6`): with
`w = (5·2^(2a+1) + 4)/28`, the number `m = 2^(a+2) w` is a witness. Uses `3 ∣ σ(w)` from
`w ≡ 2 (mod 3)`; no primality of `w`. -/
theorem mersenne_zero_mod_three {a w : ℕ} (ha : 2 ≤ a) (hM : (2 ^ (2 * a + 1) - 1).Prime)
    (hw : 28 * w = 5 * 2 ^ (2 * a + 1) + 4) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  have hZ : 2 ^ (2 * a + 1) = 32 * 2 ^ (2 * a - 4) := by
    rw [show 2 * a + 1 = 5 + (2 * a - 4) by omega, pow_add]; norm_num
  have hZ1 : 1 ≤ 2 ^ (2 * a - 4) := Nat.one_le_two_pow
  have h3 := two_pow_odd_mod_three a
  have hs1 : sigma 1 1 = 1 := isMultiplicative_sigma.map_one
  have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
  refine mersenne_scheme (e := 2) (R := 1) (w := w) (τ := 3) hM one_pos
    (Nat.coprime_one_left _) ?_ ?_ (Nat.coprime_one_right _) (three_dvd_sigma ?_) ?_
  · rw [Nat.odd_iff]; omega
  · exact mersenne_aux0 (by omega) hM hw
  · omega
  · rw [hs1, h22]
    refine Dvd.intro 7 ?_
    generalize 2 ^ (2 * a + 1) = X at *
    omega

/-- **Mersenne family, `a ≡ 2 (mod 3)`** (exponent `2a+1 ≡ 5 mod 6`): with
`w = (65·2^(2a+1) - 8)/56`, if `7 ∤ w` (true unless `a ≡ 20 mod 21`) the number
`m = 2^(a+3)·7²·w` is a witness: `m + n = 2^a · σ(7²) · (2^(2a+4) - 1)`. -/
theorem mersenne_two_mod_three {a w : ℕ} (ha : 2 ≤ a) (hM : (2 ^ (2 * a + 1) - 1).Prime)
    (hw : 56 * w + 8 = 65 * 2 ^ (2 * a + 1)) (h7 : ¬ 7 ∣ w) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  have hZ : 2 ^ (2 * a + 1) = 32 * 2 ^ (2 * a - 4) := by
    rw [show 2 * a + 1 = 5 + (2 * a - 4) by omega, pow_add]; norm_num
  have hMp := hM
  set X := 2 ^ (2 * a + 1) with hX
  set Z := 2 ^ (2 * a - 4)
  have hZ1 : 1 ≤ Z := Nat.one_le_two_pow
  have hwodd : Odd w := by rw [Nat.odd_iff]; omega
  have p7 : Nat.Prime 7 := by norm_num
  have hwM : Nat.Coprime w (X - 1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hMp).2 ?_).symm
    intro hd
    have h56 : X - 1 ∣ 56 * w := hd.mul_left 56
    have e : 56 * w = 65 * (X - 1) + 57 := by omega
    rw [e] at h56
    have h57 : X - 1 ∣ 57 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 h56
    have hle := Nat.le_of_dvd (by norm_num) h57
    have hZe : Z = 1 := by omega
    rw [hZ, hZe] at h57
    norm_num at h57
  have hR : Nat.Coprime 49 (2 * (X - 1)) := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num]
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd p7).2 ?_)
    intro hd
    rcases (Nat.Prime.dvd_mul p7).1 hd with h | h
    · norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq p7 hMp).1 h
      omega
  have hwR : Nat.Coprime w 49 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num]
    exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd p7).2 h7)).symm
  have hs49 : sigma 1 49 = 57 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num, sigma_one_apply_prime_pow p7]
    simp [Finset.sum_range_succ]
  have hr := mersenne_scheme (a := a) (e := 3) (R := 49) (w := w) (τ := 1) hMp (by norm_num)
    hR hwodd hwM hwR (one_dvd _)
    (by
      rw [hs49, one_mul]
      refine dvd_of_eq ?_
      have : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [← hX, this]; omega)
  exact hr

/-- **Mersenne family, `a ≡ 6 (mod 7)`**: with `w = (2080895·2^(2a+1) - 16256)/2064512`, if
`127 ∤ w` the number `m = 2^(a+7)·127²·w` is a witness: `m + n = 2^a · σ(127²) · (2^(2a+8) - 1)`.
Together with the previous theorem this leaves only `a ≡ -1 (mod 2667)` in the class
`a ≡ 2 (mod 3)`. -/
theorem mersenne_six_mod_seven {a w : ℕ} (ha : 11 ≤ a) (hM : (2 ^ (2 * a + 1) - 1).Prime)
    (hw : 2064512 * w + 16256 = 2080895 * 2 ^ (2 * a + 1)) (h127 : ¬ 127 ∣ w) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  have hZ : 2 ^ (2 * a + 1) = 8388608 * 2 ^ (2 * a - 22) := by
    rw [show 2 * a + 1 = 23 + (2 * a - 22) by omega, pow_add]; norm_num
  have hMp := hM
  set X := 2 ^ (2 * a + 1) with hX
  set Z := 2 ^ (2 * a - 22)
  have hZ1 : 1 ≤ Z := Nat.one_le_two_pow
  have hwodd : Odd w := by rw [Nat.odd_iff]; omega
  have p127 : Nat.Prime 127 := by norm_num
  have hwM : Nat.Coprime w (X - 1) := by
    refine ((Nat.Prime.coprime_iff_not_dvd hMp).2 ?_).symm
    intro hd
    have h56 : X - 1 ∣ 2064512 * w := hd.mul_left 2064512
    have e : 2064512 * w = 2080895 * (X - 1) + 2064639 := by omega
    rw [e] at h56
    have h57 : X - 1 ∣ 2064639 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 h56
    have hle := Nat.le_of_dvd (by norm_num) h57
    omega
  have hR : Nat.Coprime 16129 (2 * (X - 1)) := by
    rw [show (16129 : ℕ) = 127 ^ 2 by norm_num]
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd p127).2 ?_)
    intro hd
    rcases (Nat.Prime.dvd_mul p127).1 hd with h | h
    · norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq p127 hMp).1 h
      omega
  have hwR : Nat.Coprime w 16129 := by
    rw [show (16129 : ℕ) = 127 ^ 2 by norm_num]
    exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd p127).2 h127)).symm
  have hs : sigma 1 16129 = 16257 := by
    rw [show (16129 : ℕ) = 127 ^ 2 by norm_num, sigma_one_apply_prime_pow p127]
    simp [Finset.sum_range_succ]
  have hr := mersenne_scheme (a := a) (e := 7) (R := 16129) (w := w) (τ := 1) hMp (by norm_num)
    hR hwodd hwM hwR (one_dvd _)
    (by
      rw [hs, one_mul]
      refine dvd_of_eq ?_
      have : (2 : ℕ) ^ 7 = 128 := by norm_num
      rw [← hX, this]; omega)
  exact hr

lemma mers_crit_aux {y : ℕ} (hy : 4 ≤ y) (hp : (2 * y - 1).Prime) :
    Nat.Coprime (5 * y - 1) (2 * y - 1) := by
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_).symm
  intro hd
  obtain ⟨k, hk⟩ := hd
  have e : 2 * (5 * y - 1) = 5 * (2 * y - 1) + 3 := by omega
  have h3 : 2 * y - 1 ∣ 3 := by
    refine (Nat.dvd_add_right (Dvd.intro_left 5 rfl : 2 * y - 1 ∣ 5 * (2 * y - 1))).1 ?_
    rw [← e, hk]; exact Dvd.intro (2 * k) (by ring)
  have hle : 2 * y - 1 ≤ 3 := Nat.le_of_dvd (by norm_num) h3
  omega

/-- **Mersenne criterion.** For `n = 2^a (2^(2a+1) - 1)` with the second factor prime,
`m = 2^(a+1) (5·4^a - 1)` is a witness as soon as `3 ∣ σ(5·4^a - 1)`, i.e. as soon as
`5·4^a - 1` has a prime factor `≡ 2 (mod 3)` to an odd power (or `≡ 1 (mod 3)` to a power
`≡ 2 (mod 3)`). Here `m + n = 3 · 2^a · (2^(2a+2) - 1)`. -/
theorem mersenne_criterion {a : ℕ} (ha : 1 ≤ a) (hM : (2 ^ (2 * a + 1) - 1).Prime)
    (h3 : 3 ∣ sigma 1 (5 * 4 ^ a - 1)) :
    ∃ m : ℕ, 0 < m ∧
      m + 2 ^ a * (2 ^ (2 * a + 1) - 1) ∣ sigma 1 (m * (2 ^ a * (2 ^ (2 * a + 1) - 1))) := by
  have hX : 2 ^ (2 * a + 1) = 2 * 4 ^ a := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hy : 4 ≤ 4 ^ a := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hs1 : sigma 1 1 = 1 := isMultiplicative_sigma.map_one
  have h21 : (2 : ℕ) ^ 1 = 2 := by norm_num
  refine mersenne_scheme (e := 1) (R := 1) (w := 5 * 4 ^ a - 1) (τ := 3) hM one_pos
    (Nat.coprime_one_left _) ?_ ?_ (Nat.coprime_one_right _) h3 ?_
  · rw [Nat.odd_iff]
    obtain ⟨z, hz⟩ : ∃ z, 4 ^ a = 4 * z := ⟨4 ^ (a - 1), by
      rw [← pow_succ']; congr 1; omega⟩
    omega
  · rw [hX]; rw [hX] at hM; exact mers_crit_aux hy hM
  · rw [hs1, h21, hX]
    refine dvd_of_eq ?_
    generalize 4 ^ a = y at *
    omega

end A248008

#print axioms A248008.twentyfour_dvd_sigma
#print axioms A248008.a248008_unitary_boost
#print axioms A248008.a248008_lemmaA_boost
#print axioms A248008.a248008_supported_boost
#print axioms A248008.large_prime_witness
#print axioms A248008.mersenne_zero_mod_three
#print axioms A248008.mersenne_two_mod_three
#print axioms A248008.mersenne_six_mod_seven
#print axioms A248008.mersenne_criterion
