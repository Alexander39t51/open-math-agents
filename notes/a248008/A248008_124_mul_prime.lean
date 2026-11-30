import Boost
import Master

/-!
# A248008 for every `n = 124 q = 4 · 31 · q`

`124 = 2^2 · (2^5 - 1)` is the first Mersenne block.  Every prime `q ∉ {2, 31}` gets an explicit
witness, in seven cases.  The point is that the Mersenne prime `31 = σ(2^4)` may simply be left
out of `m + n`:

`31 ∤ q + 1`:
* `q ≡ 3 (mod 4)`:   `m = 4 q + 128`       (`U = 2^4 · 31 · q`, boost `4`)
* `q ≡ 1 (mod 3)`:   `m = 68 q + 192`      (`U = 2^4 · 31 · q`, boost `6`)
* `q ≡ 5 (mod 8)`:   `m = 2 q + 126`       (`U = 2^5 · 31 · q`)
* `q ≡ 17 (mod 24)`: `m = 254 q + 378`     (`U = 2^5 · 31 · q`, boost `3`)

`31 ∣ q + 1` (then `31` is merged):
* `q ≡ 7 (mod 8)`:   `m = 31 (327 q + 331)`  (`U = 2^4 · 31^2 · q`)
* `q ≡ 3 (mod 8)`:   `m = 62 (329 q + 331)`  (`U = 2^4 · 31^2 · q`, boost `4`)
* `q ≡ 1 (mod 4)`, `q + 1 = 62 i`: `m = 31 (2069 i + 4)` or `31 (6703 i + 4)`
  (`U = 2^2 · 31^2 · q`; `31` cannot divide both cofactors).
-/

open ArithmeticFunction

namespace A248008

lemma cert {m n U w τ : ℕ} (h : m * n = U * w) (hc : Nat.Coprime U w) (hτ : τ ∣ sigma 1 w)
    (hd : m + n ∣ τ * sigma 1 U) : m + n ∣ sigma 1 (m * n) := by
  rw [h, isMultiplicative_sigma.map_mul_of_coprime hc, mul_comm]
  exact hd.trans (Nat.mul_dvd_mul_right hτ _)

lemma p31 : Nat.Prime 31 := by norm_num
lemma p331 : Nat.Prime 331 := by norm_num

lemma cop_two_31 {a b w : ℕ} (hodd : w % 2 = 1) (h31 : ¬ 31 ∣ w) :
    Nat.Coprime (2 ^ a * 31 ^ b) w := by
  refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) (Nat.Coprime.pow_left _ ?_)
  · exact Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)
  · exact (p31.coprime_iff_not_dvd).2 h31

lemma not_dvd_const {q c : ℕ} (hq : q.Prime) (h : ¬ q ∣ c) {A w : ℕ} (hw : A * w = B * q + c) :
    ¬ q ∣ w := by
  intro hd
  have h1 : q ∣ B * q + c := by rw [← hw]; exact hd.mul_left A
  exact h ((Nat.dvd_add_right (dvd_mul_left q B)).1 h1)

lemma q_not_dvd_two_pow {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ¬ q ∣ 2 ^ k := fun h =>
  hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))

lemma q_not_dvd_prime_pow {q p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    ¬ q ∣ p ^ k := fun h =>
  hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h))

lemma s16 : sigma 1 (2 ^ 4) = 31 := by decide
lemma s32 : sigma 1 (2 ^ 5) = 63 := by decide
lemma s4 : sigma 1 (2 ^ 2) = 7 := by decide
lemma s31 : sigma 1 (31 ^ 1) = 32 := by
  rw [pow_one, sigma_one_apply, p31.sum_divisors]
lemma s961 : sigma 1 (31 ^ 2) = 993 := by rw [sigma_prime_sq' p31]; norm_num

/-- `σ(2^a · 31^b · q)` for a prime `q ∉ {2, 31}`. -/
lemma sigma_block {a b q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq31 : q ≠ 31) :
    sigma 1 (2 ^ a * 31 ^ b * q) = sigma 1 (2 ^ a) * sigma 1 (31 ^ b) * (q + 1) := by
  have c1 : Nat.Coprime (2 ^ a) (31 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  have c2 : Nat.Coprime (2 ^ a * 31 ^ b) q := by
    refine (Nat.Coprime.mul_left ?_ ?_)
    · exact ((hq.coprime_iff_not_dvd).2 (q_not_dvd_two_pow hq hq2)).symm
    · exact ((hq.coprime_iff_not_dvd).2 (q_not_dvd_prime_pow hq p31 hq31)).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_one_apply (n := q), hq.sum_divisors]

lemma cop_block {a b q w : ℕ} (hq : q.Prime) (hodd : w % 2 = 1) (h31 : ¬ 31 ∣ w)
    (hqw : ¬ q ∣ w) : Nat.Coprime (2 ^ a * 31 ^ b * q) w :=
  Nat.Coprime.mul_left (cop_two_31 hodd h31) ((hq.coprime_iff_not_dvd).2 hqw)

/-- `q ≡ 3 (mod 4)`, `31 ∤ q + 1`: `m = 4 q + 128`. -/
theorem b124_a {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (h31 : ¬ 31 ∣ q + 1) (hq31 : q ≠ 31) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hq2 : q ≠ 2 := by rintro rfl; omega
  refine ⟨4 * q + 128, by omega, ?_⟩
  refine cert (U := 2 ^ 4 * 31 ^ 1 * q) (w := q + 32) (τ := 4) (by ring) ?_ ?_ ?_
  · refine cop_block hq (by omega) (by omega) ?_
    exact not_dvd_const (B := 1) (A := 1) hq (q_not_dvd_two_pow (k := 5) hq hq2) (by ring)
  · exact four_dvd_sigma (by omega)
  · rw [sigma_block hq hq2 hq31, s16, s31]
    exact ⟨31, by ring⟩

/-- `q ≡ 1 (mod 3)`, `31 ∤ q + 1`: `m = 68 q + 192`. -/
theorem b124_b {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 1) (h31 : ¬ 31 ∣ q + 1)
    (hq31 : q ≠ 31) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
  have hq3' : q ≠ 3 := by rintro rfl; omega
  refine ⟨68 * q + 192, by omega, ?_⟩
  refine cert (U := 2 ^ 4 * 31 ^ 1 * q) (w := 17 * q + 48) (τ := 6) (by ring) ?_ ?_ ?_
  · refine cop_block hq (by omega) (by omega) ?_
    refine not_dvd_const (B := 17) (A := 1) (c := 2 ^ 4 * 3) hq ?_ (by ring)
    intro h
    rcases (hq.dvd_mul).1 h with h | h
    · exact q_not_dvd_two_pow hq hq2 h
    · exact hq3' ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h)
  · exact six_dvd_sigma (by omega)
  · rw [sigma_block hq hq2 hq31, s16, s31]
    exact ⟨31, by ring⟩

/-- `q ≡ 5 (mod 8)`, `31 ∤ q + 1`: `m = 2 q + 126`. -/
theorem b124_c {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 5) (h31 : ¬ 31 ∣ q + 1) (hq31 : q ≠ 31) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq3 : q ≠ 3 := by rintro rfl; omega
  have hq7 : q ≠ 7 := by rintro rfl; omega
  obtain ⟨w, hw⟩ : ∃ w, 4 * w = 1 * q + 3 ^ 2 * 7 := ⟨(q + 63) / 4, by omega⟩
  refine ⟨2 * q + 126, by omega, ?_⟩
  have hm : 2 * q + 126 = 8 * w := by omega
  refine cert (U := 2 ^ 5 * 31 ^ 1 * q) (w := w) (τ := 1) (by rw [hm]; ring) ?_ (one_dvd _) ?_
  · refine cop_block hq (by omega) (by omega) ?_
    refine not_dvd_const hq ?_ hw
    intro h
    rcases (hq.dvd_mul).1 h with h | h
    · exact q_not_dvd_prime_pow hq Nat.prime_three hq3 h
    · exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
  · rw [sigma_block hq hq2 hq31, s32, s31]
    exact ⟨16, by ring⟩

/-- `q ≡ 17 (mod 24)`, `31 ∤ q + 1`: `m = 254 q + 378`. -/
theorem b124_d {q : ℕ} (hq : q.Prime) (hq24 : q % 24 = 17) (h31 : ¬ 31 ∣ q + 1)
    (hq31 : q ≠ 31) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq3 : q ≠ 3 := by rintro rfl; omega
  have hq7 : q ≠ 7 := by rintro rfl; omega
  obtain ⟨w, hw⟩ : ∃ w, 4 * w = 127 * q + 3 ^ 3 * 7 := ⟨(127 * q + 189) / 4, by omega⟩
  refine ⟨254 * q + 378, by omega, ?_⟩
  have hm : 254 * q + 378 = 8 * w := by omega
  refine cert (U := 2 ^ 5 * 31 ^ 1 * q) (w := w) (τ := 3) (by rw [hm]; ring) ?_ ?_ ?_
  · refine cop_block hq (by omega) (by omega) ?_
    refine not_dvd_const hq ?_ hw
    intro h
    rcases (hq.dvd_mul).1 h with h | h
    · exact q_not_dvd_prime_pow hq Nat.prime_three hq3 h
    · exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
  · exact three_dvd_sigma (by omega)
  · rw [sigma_block hq hq2 hq31, s32, s31]
    exact ⟨16, by ring⟩

/-- `q ≡ 7 (mod 8)`, `31 ∣ q + 1`: `m = 31 (327 q + 331)`. -/
theorem b124_e {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 7) (h31 : 31 ∣ q + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq31 : q ≠ 31 := by rintro rfl; omega
  have hq331 : q ≠ 331 := by rintro rfl; omega
  obtain ⟨w, hw⟩ : ∃ w, 4 * w = 327 * q + 331 := ⟨(327 * q + 331) / 4, by omega⟩
  refine ⟨31 * (327 * q + 331), by omega, ?_⟩
  have hm : 31 * (327 * q + 331) = 124 * w := by omega
  refine cert (U := 2 ^ 4 * 31 ^ 2 * q) (w := w) (τ := 1) (by rw [hm]; ring) ?_ (one_dvd _) ?_
  · refine cop_block hq (by omega) (by omega) ?_
    exact not_dvd_const hq
      (fun h => hq331 ((Nat.prime_dvd_prime_iff_eq hq p331).1 h)) hw
  · rw [sigma_block hq hq2 hq31, s16, s961]
    exact ⟨3, by ring⟩

/-- `q ≡ 3 (mod 8)`, `31 ∣ q + 1`: `m = 62 (329 q + 331)`. -/
theorem b124_f {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (h31 : 31 ∣ q + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq31 : q ≠ 31 := by rintro rfl; omega
  have hq331 : q ≠ 331 := by rintro rfl; omega
  obtain ⟨w, hw⟩ : ∃ w, 2 * w = 329 * q + 331 := ⟨(329 * q + 331) / 2, by omega⟩
  refine ⟨62 * (329 * q + 331), by omega, ?_⟩
  have hm : 62 * (329 * q + 331) = 124 * w := by omega
  refine cert (U := 2 ^ 4 * 31 ^ 2 * q) (w := w) (τ := 4) (by rw [hm]; ring) ?_ ?_ ?_
  · refine cop_block hq (by omega) (by omega) ?_
    exact not_dvd_const hq
      (fun h => hq331 ((Nat.prime_dvd_prime_iff_eq hq p331).1 h)) hw
  · exact four_dvd_sigma (by omega)
  · rw [sigma_block hq hq2 hq31, s16, s961]
    exact ⟨6, by ring⟩

/-- `q ≡ 1 (mod 4)`, `31 ∣ q + 1`: with `q + 1 = 62 i`, one of `31 (2069 i + 4)`,
`31 (6703 i + 4)` is a witness. -/
theorem b124_g {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (h31 : 31 ∣ q + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hq31 : q ≠ 31 := by rintro rfl; omega
  have hq3 : q ≠ 3 := by rintro rfl; omega
  have hq7 : q ≠ 7 := by rintro rfl; omega
  have hq331 : q ≠ 331 := by rintro rfl; omega
  obtain ⟨i, hi⟩ : ∃ i, q + 1 = 62 * i := ⟨(q + 1) / 62, by omega⟩
  have hi1 : 1 ≤ i := by omega
  have hiodd : i % 2 = 1 := by omega
  have hqi : ¬ q ∣ i := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hq2317 : ¬ q ∣ 7 * 331 := fun h => by
    rcases (hq.dvd_mul).1 h with h | h
    · exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
    · exact hq331 ((Nat.prime_dvd_prime_iff_eq hq p331).1 h)
  have hq6951 : ¬ q ∣ 3 * (7 * 331) := fun h => by
    rcases (hq.dvd_mul).1 h with h | h
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h)
    · exact hq2317 h
  have hsU : sigma 1 (2 ^ 2 * 31 ^ 2 * q) = 7 * 993 * (62 * i) := by
    rw [sigma_block hq hq2 hq31, s4, s961, hi]
  have h4q : 4 * q + 4 = 248 * i := by omega
  have hq2317' : ¬ q ∣ 2317 := by rw [show (2317 : ℕ) = 7 * 331 by norm_num]; exact hq2317
  have hq6951' : ¬ q ∣ 6951 := by rw [show (6951 : ℕ) = 3 * (7 * 331) by norm_num]; exact hq6951
  -- generic step for a multiplier `g ∈ {2317, 6951}`, `c = g - 248`
  have step : ∀ g c e : ℕ, g = c + 248 → c % 2 = 1 → ¬ q ∣ g → g * e = 13902 →
      ¬ 31 ∣ c * i + 4 → ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
    intro g c e hg hc hqg hgd hn31
    have e1 : c * i + 4 + 4 * q = g * i := by rw [hg, add_mul]; omega
    refine ⟨31 * (c * i + 4), by positivity, ?_⟩
    refine cert (U := 2 ^ 2 * 31 ^ 2 * q) (w := c * i + 4) (τ := 1) (by ring) ?_ (one_dvd _) ?_
    · refine cop_block hq ?_ hn31 ?_
      · have : (c * i) % 2 = 1 := by rw [Nat.mul_mod, hc, hiodd]
        omega
      · intro h
        have h1 : q ∣ g * i := by rw [← e1]; exact Dvd.dvd.add h (dvd_mul_left q 4)
        rcases (hq.dvd_mul).1 h1 with h2 | h2
        · exact hqg h2
        · exact hqi h2
    · rw [hsU, one_mul]
      have e2 : 31 * (c * i + 4) + 124 * q = 31 * (g * i) := by rw [← e1]; ring
      rw [e2]
      refine ⟨e, ?_⟩
      rw [show 31 * (g * i) * e = 31 * i * (g * e) by ring, hgd]; ring
  by_cases hA : 31 ∣ 2069 * i + 4
  · refine step 6951 6703 2 (by norm_num) (by norm_num) hq6951' (by norm_num) ?_
    intro hB
    omega
  · exact step 2317 2069 6 (by norm_num) (by norm_num) hq2317' (by norm_num) hA

/-- **Every `n = 124 q`**, `q` a prime other than `2` and `31`, has a witness. -/
theorem a248008_124_mul_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq31 : q ≠ 31) :
    ∃ m : ℕ, 0 < m ∧ m + 124 * q ∣ sigma 1 (m * (124 * q)) := by
  have hodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
  by_cases h31 : 31 ∣ q + 1
  · have h8 : q % 8 = 7 ∨ q % 8 = 3 ∨ q % 4 = 1 := by clear h31 hq hq2 hq31; omega
    rcases h8 with h | h | h
    · exact b124_e hq h h31
    · exact b124_f hq h h31
    · exact b124_g hq h h31
  · by_cases h4 : q % 4 = 3
    · exact b124_a hq h4 h31 hq31
    · by_cases h8 : q % 8 = 5
      · exact b124_c hq h8 h31 hq31
      · by_cases h3 : q % 3 = 1
        · exact b124_b hq hq2 h3 h31 hq31
        · have hq3 : q % 3 ≠ 0 := fun h0 => by
            have : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1
              (Nat.dvd_of_mod_eq_zero h0)).symm
            omega
          exact b124_d hq (by omega) h31 hq31

end A248008

#print axioms A248008.a248008_124_mul_prime
