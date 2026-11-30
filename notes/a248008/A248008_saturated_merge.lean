import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A248008: the saturated merge theorem

Write `n = K · V` with `gcd(K, V) = 1` (`K` is the "merged" part, any number, even or odd).

* `saturated_merge`: if every prime `p ∣ K` satisfies `K p ∣ σ(K²) σ(V)` (the `p`-part of
  `σ(K² V)` is strictly larger than the `p`-part of `K`) and `gcd(V, σ(K²) σ(V)) = 1`, then
  `m = σ(K² V) - n` is a witness.  `K = 1` is Lemma A.
* `saturated_merge_crit`: the same with one extra prime `x ∥ n` that only divides `σ(K² V)` to
  the first power; then one of `σ(K² V) - n`, `σ(K² V)/2 - n` is a witness.

No auxiliary prime and no Goldbach-type hypothesis is used.  Numerically the first rule alone
covers about 60% of all `n ≤ 10⁶` (it applies to "nondeficient" even numbers, the case that
previously needed a Goldbach-type assumption), and the heuristic density of its domain is 1.
-/

open ArithmeticFunction

namespace A248008

lemma self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

lemma lt_sigma {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.2 (by omega)
  have hn' : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ hn']
  have : 0 < ∑ i ∈ n.divisors.erase n, i :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Finset.mem_erase.2 ⟨by omega, h1⟩, one_pos⟩
  omega

/-- Core certificate for a merged part `K`. -/
theorem merge_K_core {K V D : ℕ} (hKV : Nat.Coprime K V) (hlt : K * V < D)
    (hDd : D ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D)
    (hwK : ∀ w, D - K * V = K * w → Nat.Coprime w K) (hDV : Nat.Coprime D V) :
    ∃ m : ℕ, 0 < m ∧ m + K * V ∣ sigma 1 (m * (K * V)) := by
  refine ⟨D - K * V, by omega, ?_⟩
  obtain ⟨w, hw⟩ : K ∣ D - K * V := Nat.dvd_sub hKD (dvd_mul_right _ _)
  have cwK : Nat.Coprime w K := hwK w hw
  have hmV : Nat.Coprime (D - K * V) V := by
    have e : D - K * V + K * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - K * V) V K, e]
    exact hDV
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have key : (D - K * V) * (K * V) = K ^ 2 * V * w := by rw [hw]; ring
  have c1 : Nat.Coprime (K ^ 2 * V) w :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ cwK.symm) cwV.symm
  have c2 : Nat.Coprime (K ^ 2) V := Nat.Coprime.pow_left _ hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, show D - K * V + K * V = D by omega]
  exact hDd.mul_right _

/-- **Saturated merge theorem.** -/
theorem saturated_merge {K V : ℕ} (hK : 0 < K) (hV : 0 < V) (h1 : 1 < K * V)
    (hKV : Nat.Coprime K V)
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ sigma 1 (K ^ 2) * sigma 1 V)
    (hcop : Nat.Coprime V (sigma 1 (K ^ 2) * sigma 1 V)) :
    ∃ m : ℕ, 0 < m ∧ m + K * V ∣ sigma 1 (m * (K * V)) := by
  set D := sigma 1 (K ^ 2) * sigma 1 V with hD
  have hlt : K * V < D := by
    have hK2 : K ^ 2 ≤ sigma 1 (K ^ 2) := self_le_sigma (by positivity)
    have hVs : V ≤ sigma 1 V := self_le_sigma hV
    rcases Nat.lt_or_ge 1 K with hK1 | hK1
    · have : K * V < K ^ 2 * V := by
        have : K < K ^ 2 := by nlinarith
        exact Nat.mul_lt_mul_of_pos_right this hV
      calc K * V < K ^ 2 * V := this
        _ ≤ D := Nat.mul_le_mul hK2 hVs
    · have hK1' : K = 1 := by omega
      subst hK1'
      have hV1 : 1 < V := by omega
      have := lt_sigma hV1
      calc 1 * V < sigma 1 V := by omega
        _ = 1 * sigma 1 V := by ring
        _ ≤ D := Nat.mul_le_mul_right _ (by simpa using hK2)
  have hKD : K ∣ D := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hK) with h | h
    · rw [← h]; exact one_dvd _
    · obtain ⟨p, hp, hpK⟩ := Nat.exists_prime_and_dvd (by omega : K ≠ 1)
      exact (dvd_mul_right K p).trans (hsat p hp hpK)
  refine merge_K_core hKV hlt dvd_rfl hKD ?_ hcop.symm
  intro w hw
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpK
  -- K p ∣ D - n and K p ∣ D, so K p ∣ n = K V, so p ∣ V
  have h1' : K * p ∣ D - K * V := by rw [hw]; exact Nat.mul_dvd_mul_left K hpw
  have h2' : K * p ∣ D := hsat p hp hpK
  have h3' : K * p ∣ K * V := by
    have e : K * V = D - (D - K * V) := by omega
    rw [e]; exact Nat.dvd_sub h2' h1'
  have hpV : p ∣ V := Nat.dvd_of_mul_dvd_mul_left hK h3'
  have := Nat.dvd_gcd hpK hpV
  rw [hKV] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

lemma sigma_prime_sq' {x : ℕ} (hx : x.Prime) : sigma 1 (x ^ 2) = x ^ 2 + x + 1 := by
  rw [sigma_one_apply_prime_pow hx]
  simp [Finset.sum_range_succ]
  ring

/-- **Saturated merge with one critical prime.** `n = K₀ · x · V`, `x` an odd prime not dividing
`K₀ V`. Write `σ(K₀²)(x² + x + 1)σ(V) = 2 D₁`. If every prime `p ∣ K₀` has `K₀ p ∣ D₁`,
`x ∣ D₁`, `gcd(V, 2 D₁) = 1` and `n < D₁`, then `m = 2 D₁ - n` or `m = D₁ - n` is a witness. -/
theorem saturated_merge_crit {K0 x V D1 : ℕ} (hK0 : 0 < K0) (hx : x.Prime) (hx2 : x ≠ 2)
    (hxK : ¬ x ∣ K0) (hxV : ¬ x ∣ V) (hKV : Nat.Coprime K0 V)
    (hD : sigma 1 (K0 ^ 2) * (x ^ 2 + x + 1) * sigma 1 V = 2 * D1)
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K0 → K0 * p ∣ D1) (hxD : x ∣ D1)
    (hcop : Nat.Coprime V (2 * D1)) (hsize : K0 * x * V < D1) :
    ∃ m : ℕ, 0 < m ∧ m + K0 * x * V ∣ sigma 1 (m * (K0 * x * V)) := by
  have cxK : Nat.Coprime x K0 := (hx.coprime_iff_not_dvd).2 hxK
  have cxV : Nat.Coprime x V := (hx.coprime_iff_not_dvd).2 hxV
  have hKxV : Nat.Coprime (K0 * x) V := Nat.Coprime.mul_left hKV cxV
  have hsK : sigma 1 ((K0 * x) ^ 2) = sigma 1 (K0 ^ 2) * (x ^ 2 + x + 1) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow _ _ cxK.symm), sigma_prime_sq' hx]
  have hDd0 : 2 * D1 ∣ sigma 1 ((K0 * x) ^ 2) * sigma 1 V := by rw [hsK, hD]
  have hDd1 : D1 ∣ sigma 1 ((K0 * x) ^ 2) * sigma 1 V := (dvd_mul_left D1 2).trans hDd0
  have hK0D : K0 ∣ D1 := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hK0) with h | h
    · rw [← h]; exact one_dvd _
    · obtain ⟨p, hp, hpK⟩ := Nat.exists_prime_and_dvd (by omega : K0 ≠ 1)
      exact (dvd_mul_right K0 p).trans (hsat p hp hpK)
  have hKD1 : K0 * x ∣ D1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd cxK.symm hK0D hxD
  have e3 : K0 * x * V = K0 * x * V := rfl
  -- primes of K₀ never divide the cofactor, for either choice of D
  have hK0w : ∀ D, D1 ∣ D → K0 * x * V < D → ∀ w, D - K0 * x * V = K0 * x * w →
      ∀ p : ℕ, p.Prime → p ∣ w → ¬ p ∣ K0 := by
    intro D hD1D hlt w hw p hp hpw hpK
    have a1 : K0 * p ∣ D - K0 * x * V := by
      rw [hw]; exact ⟨x * (w / p), by
        obtain ⟨u, rfl⟩ := hpw
        rw [Nat.mul_div_cancel_left _ hp.pos]; ring⟩
    have a2 : K0 * p ∣ D := (hsat p hp hpK).trans hD1D
    have a3 : K0 * p ∣ K0 * (x * V) := by
      have e : K0 * (x * V) = D - (D - K0 * x * V) := by
        have : K0 * (x * V) = K0 * x * V := by ring
        omega
      rw [e]; exact Nat.dvd_sub a2 a1
    have hpxV : p ∣ x * V := Nat.dvd_of_mul_dvd_mul_left hK0 a3
    rcases (hp.dvd_mul).1 hpxV with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp hx).1 h
      subst this; exact hxK hpK
    · have := Nat.dvd_gcd hpK h
      rw [hKV] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  -- the certificate for a given D, provided x² K₀ does not divide D - n
  have cert : ∀ D, D1 ∣ D → D ∣ sigma 1 ((K0 * x) ^ 2) * sigma 1 V → K0 * x * V < D →
      Nat.Coprime D V → (∀ w, D - K0 * x * V = K0 * x * w → ¬ x ∣ w) →
      ∃ m : ℕ, 0 < m ∧ m + K0 * x * V ∣ sigma 1 (m * (K0 * x * V)) := by
    intro D hD1D hDd hlt hDV hxw
    refine merge_K_core hKxV hlt hDd (hKD1.trans hD1D) ?_ hDV
    intro w hw
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpKx
    rcases (hp.dvd_mul).1 hpKx with h | h
    · exact hK0w D hD1D hlt w hw p hp hpw h
    · have := (Nat.prime_dvd_prime_iff_eq hp hx).1 h
      subst this; exact hxw w hw hpw
  have cV1 : Nat.Coprime D1 V := (Nat.Coprime.coprime_mul_left_right hcop).symm
  by_cases hA : ∃ w, 2 * D1 - K0 * x * V = K0 * x * w ∧ x ∣ w
  · -- 2 D₁ fails at x: use D₁
    refine cert D1 dvd_rfl hDd1 hsize cV1 ?_
    intro w1 hw1 hxw1
    obtain ⟨w0, hw0, hxw0⟩ := hA
    obtain ⟨u0, rfl⟩ := hxw0
    obtain ⟨u1, rfl⟩ := hxw1
    -- D₁ = (2D₁ - n) - (D₁ - n) and n = D₁ - (D₁ - n) are multiples of K₀ x²
    have hn2 : K0 * x * (x * (u0 - 2 * u1)) = K0 * x * V := by
      have e0 : K0 * x * (x * (u0 - 2 * u1)) = K0 * x * (x * u0) - 2 * (K0 * x * (x * u1)) := by
        rw [Nat.mul_sub, Nat.mul_sub]; ring_nf
      rw [e0, ← hw0, ← hw1]; omega
    have hpos : 0 < K0 * x := Nat.mul_pos hK0 hx.pos
    have hV' : x * (u0 - 2 * u1) = V := Nat.eq_of_mul_eq_mul_left hpos hn2
    exact hxV ⟨u0 - 2 * u1, hV'.symm⟩
  · refine cert (2 * D1) (dvd_mul_left _ _) hDd0 (by omega) hcop.symm ?_
    intro w hw hxw
    exact hA ⟨w, hw, hxw⟩

/-- **Master merge theorem.** `n = K · V`, `gcd(K, V) = 1`. Let `X` be a set of "critical"
primes, each larger than `2^c` with `c ≥ |X|` and dividing `n` exactly once. Suppose
`D₀ · 2^c ∣ σ(K²) σ(V)`, `K ∣ D₀`, `n < D₀`, `gcd(D₀ · 2^c, V) = 1`, and every prime `p ∣ K`
is either critical or saturated (`K p ∣ D₀`). Then `m = D₀ · 2^i - n` is a witness for some
`i ≤ c`: each critical prime rules out at most one `i`. -/
theorem master_merge {K V D0 : ℕ} (X : Finset ℕ) (c : ℕ) (hc : X.card ≤ c) (hK : 0 < K)
    (hKV : Nat.Coprime K V)
    (hXp : ∀ x ∈ X, x.Prime) (hXbig : ∀ x ∈ X, 2 ^ c < x) (hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ K * V)
    (hDd : D0 * 2 ^ c ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D0)
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X ∨ K * p ∣ D0)
    (hcop : Nat.Coprime (D0 * 2 ^ c) V) (hsize : K * V < D0) :
    ∃ m : ℕ, 0 < m ∧ m + K * V ∣ sigma 1 (m * (K * V)) := by
  -- a critical prime is bad for at most one exponent
  have huniq : ∀ x ∈ X, ∀ i j : ℕ, i < j → j ≤ c →
      x ^ 2 ∣ D0 * 2 ^ i - K * V → x ^ 2 ∣ D0 * 2 ^ j - K * V → False := by
    intro x hx i j hij hjc hi hj
    have hxp := hXp x hx
    have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle_i : K * V < D0 * 2 ^ i := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ h2i)
    have e2 : (2 : ℕ) ^ j = 2 ^ i * 2 ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    have h2d : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
    have hdiff : D0 * 2 ^ j - K * V = (D0 * 2 ^ i - K * V) + D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
      have : D0 * 2 ^ j = D0 * 2 ^ i + D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
        rw [e2]
        have : 2 ^ (j - i) = 1 + (2 ^ (j - i) - 1) := by omega
        nth_rewrite 1 [this]; ring
      omega
    have h3 : x ^ 2 ∣ D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
      rw [hdiff] at hj
      exact (Nat.dvd_add_right hi).1 hj
    have hlt : 2 ^ (j - i) - 1 < x := by
      have : 2 ^ (j - i) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hXbig x hx
      omega
    have hpos : 0 < 2 ^ (j - i) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcop' : Nat.Coprime (x ^ 2) (2 ^ (j - i) - 1) :=
      Nat.Coprime.pow_left _ ((hxp.coprime_iff_not_dvd).2
        (fun h => by have := Nat.le_of_dvd hpos h; omega))
    have h4 : x ^ 2 ∣ D0 * 2 ^ i := hcop'.dvd_of_dvd_mul_right h3
    have h5 : x ^ 2 ∣ K * V := by
      have e : K * V = D0 * 2 ^ i - (D0 * 2 ^ i - K * V) := by omega
      rw [e]; exact Nat.dvd_sub h4 hi
    exact hXn x hx h5
  -- pigeonhole: some exponent i ≤ c is good for every critical prime
  have hgood : ∃ i, i ≤ c ∧ ∀ x ∈ X, ¬ x ^ 2 ∣ D0 * 2 ^ i - K * V := by
    by_contra hno
    have hall : ∀ i ∈ Finset.range (c + 1), ∃ x, x ∈ X ∧ x ^ 2 ∣ D0 * 2 ^ i - K * V := by
      intro i hi
      by_contra h
      apply hno
      refine ⟨i, by simpa [Nat.lt_succ_iff] using hi, ?_⟩
      intro x hx hbad
      exact h ⟨x, hx, hbad⟩
    choose! f hf using hall
    have hcard : (Finset.range (c + 1)).card ≤ X.card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
      intro i hi j hj hij
      have hi' := (hf i (Finset.mem_coe.1 hi))
      have hj' := (hf j (Finset.mem_coe.1 hj))
      have hic : i ≤ c := by simpa [Nat.lt_succ_iff] using Finset.mem_coe.1 hi
      have hjc : j ≤ c := by simpa [Nat.lt_succ_iff] using Finset.mem_coe.1 hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact huniq (f i) hi'.1 i j h hjc hi'.2 (hij ▸ hj'.2)
      · exact huniq (f j) hj'.1 j i h hic hj'.2 (hij ▸ hi'.2)
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨i, hic, hi⟩ := hgood
  have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hdvd_i : D0 * 2 ^ i ∣ D0 * 2 ^ c :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 hic)
  have hlt : K * V < D0 * 2 ^ i := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ h2i)
  refine merge_K_core hKV hlt (hdvd_i.trans hDd) (Dvd.dvd.mul_right hKD _) ?_
    (Nat.Coprime.coprime_dvd_left hdvd_i hcop)
  intro w hw
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpK
  have h1' : K * p ∣ D0 * 2 ^ i - K * V := by rw [hw]; exact Nat.mul_dvd_mul_left K hpw
  rcases hsat p hp hpK with hpX | hps
  · -- critical: p² ∣ K p ∣ D - n
    apply hi p hpX
    obtain ⟨t, ht⟩ := hpK
    have : p ^ 2 ∣ K * p := ⟨t, by rw [ht]; ring⟩
    exact this.trans h1'
  · have h2' : K * p ∣ D0 * 2 ^ i := Dvd.dvd.mul_right hps _
    have h3' : K * p ∣ K * V := by
      have e : K * V = D0 * 2 ^ i - (D0 * 2 ^ i - K * V) := by omega
      rw [e]; exact Nat.dvd_sub h2' h1'
    have hpV : p ∣ V := Nat.dvd_of_mul_dvd_mul_left hK h3'
    have := Nat.dvd_gcd hpK hpV
    rw [hKV] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- Core certificate with a free unitary cofactor `E`: `n = E · K · V`. -/
theorem merge_KE_core {E K V D : ℕ} (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E)
    (hVE : Nat.Coprime V E) (hlt : E * K * V < D)
    (hDd : D ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D)
    (hwK : ∀ w, D - E * K * V = K * w → Nat.Coprime w K) (hDV : Nat.Coprime D V) :
    ∃ m : ℕ, 0 < m ∧ m + E * K * V ∣ sigma 1 (m * (E * K * V)) := by
  refine ⟨D - E * K * V, by omega, ?_⟩
  obtain ⟨w, hw⟩ : K ∣ D - E * K * V := Nat.dvd_sub hKD ⟨E * V, by ring⟩
  have cwK : Nat.Coprime w K := hwK w hw
  have hmV : Nat.Coprime (D - E * K * V) V := by
    have e : D - E * K * V + E * K * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - E * K * V) V (E * K), e]
    exact hDV
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have key : (D - E * K * V) * (E * K * V) = K ^ 2 * V * (E * w) := by rw [hw]; ring
  have c1 : Nat.Coprime (K ^ 2 * V) (E * w) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right hKE cwK.symm))
      (Nat.Coprime.mul_right hVE cwV.symm)
  have c2 : Nat.Coprime (K ^ 2) V := Nat.Coprime.pow_left _ hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, show D - E * K * V + E * K * V = D by omega]
  exact hDd.mul_right _

/-- **Master merge theorem with a free cofactor.** `n = E · K · V`, pairwise coprime; `E` is
arbitrary and plays no role except in the size condition `n < D₀`. Let `X` be a set of "critical"
primes, each larger than `2^c` with `c ≥ |X|` and dividing `n` exactly once. Suppose
`D₀ · 2^c ∣ σ(K²) σ(V)`, `K ∣ D₀`, `n < D₀`, `gcd(D₀ · 2^c, V) = 1`, and every prime `p ∣ K`
is either critical or saturated (`K p ∣ D₀`). Then `m = D₀ · 2^i - n` is a witness for some
`i ≤ c`: each critical prime rules out at most one `i`. -/
theorem master_merge_E {E K V D0 : ℕ} (X : Finset ℕ) (c : ℕ) (hc : X.card ≤ c) (hK : 0 < K)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hXp : ∀ x ∈ X, x.Prime) (hXbig : ∀ x ∈ X, 2 ^ c < x) (hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ E * K * V)
    (hDd : D0 * 2 ^ c ∣ sigma 1 (K ^ 2) * sigma 1 V) (hKD : K ∣ D0)
    (hsat : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X ∨ K * p ∣ D0)
    (hcop : Nat.Coprime (D0 * 2 ^ c) V) (hsize : E * K * V < D0) :
    ∃ m : ℕ, 0 < m ∧ m + E * K * V ∣ sigma 1 (m * (E * K * V)) := by
  -- a critical prime is bad for at most one exponent
  have huniq : ∀ x ∈ X, ∀ i j : ℕ, i < j → j ≤ c →
      x ^ 2 ∣ D0 * 2 ^ i - E * K * V → x ^ 2 ∣ D0 * 2 ^ j - E * K * V → False := by
    intro x hx i j hij hjc hi hj
    have hxp := hXp x hx
    have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle_i : E * K * V < D0 * 2 ^ i := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ h2i)
    have e2 : (2 : ℕ) ^ j = 2 ^ i * 2 ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    have h2d : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
    have hdiff : D0 * 2 ^ j - E * K * V = (D0 * 2 ^ i - E * K * V) + D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
      have : D0 * 2 ^ j = D0 * 2 ^ i + D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
        rw [e2]
        have : 2 ^ (j - i) = 1 + (2 ^ (j - i) - 1) := by omega
        nth_rewrite 1 [this]; ring
      omega
    have h3 : x ^ 2 ∣ D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
      rw [hdiff] at hj
      exact (Nat.dvd_add_right hi).1 hj
    have hlt : 2 ^ (j - i) - 1 < x := by
      have : 2 ^ (j - i) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hXbig x hx
      omega
    have hpos : 0 < 2 ^ (j - i) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcop' : Nat.Coprime (x ^ 2) (2 ^ (j - i) - 1) :=
      Nat.Coprime.pow_left _ ((hxp.coprime_iff_not_dvd).2
        (fun h => by have := Nat.le_of_dvd hpos h; omega))
    have h4 : x ^ 2 ∣ D0 * 2 ^ i := hcop'.dvd_of_dvd_mul_right h3
    have h5 : x ^ 2 ∣ E * K * V := by
      have e : E * K * V = D0 * 2 ^ i - (D0 * 2 ^ i - E * K * V) := by omega
      rw [e]; exact Nat.dvd_sub h4 hi
    exact hXn x hx h5
  -- pigeonhole: some exponent i ≤ c is good for every critical prime
  have hgood : ∃ i, i ≤ c ∧ ∀ x ∈ X, ¬ x ^ 2 ∣ D0 * 2 ^ i - E * K * V := by
    by_contra hno
    have hall : ∀ i ∈ Finset.range (c + 1), ∃ x, x ∈ X ∧ x ^ 2 ∣ D0 * 2 ^ i - E * K * V := by
      intro i hi
      by_contra h
      apply hno
      refine ⟨i, by simpa [Nat.lt_succ_iff] using hi, ?_⟩
      intro x hx hbad
      exact h ⟨x, hx, hbad⟩
    choose! f hf using hall
    have hcard : (Finset.range (c + 1)).card ≤ X.card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
      intro i hi j hj hij
      have hi' := (hf i (Finset.mem_coe.1 hi))
      have hj' := (hf j (Finset.mem_coe.1 hj))
      have hic : i ≤ c := by simpa [Nat.lt_succ_iff] using Finset.mem_coe.1 hi
      have hjc : j ≤ c := by simpa [Nat.lt_succ_iff] using Finset.mem_coe.1 hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact huniq (f i) hi'.1 i j h hjc hi'.2 (hij ▸ hj'.2)
      · exact huniq (f j) hj'.1 j i h hic hj'.2 (hij ▸ hi'.2)
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨i, hic, hi⟩ := hgood
  have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hdvd_i : D0 * 2 ^ i ∣ D0 * 2 ^ c :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 hic)
  have hlt : E * K * V < D0 * 2 ^ i := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ h2i)
  refine merge_KE_core hKV hKE hVE hlt (hdvd_i.trans hDd) (Dvd.dvd.mul_right hKD _) ?_
    (Nat.Coprime.coprime_dvd_left hdvd_i hcop)
  intro w hw
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpK
  have h1' : K * p ∣ D0 * 2 ^ i - E * K * V := by rw [hw]; exact Nat.mul_dvd_mul_left K hpw
  rcases hsat p hp hpK with hpX | hps
  · -- critical: p² ∣ K p ∣ D - n
    apply hi p hpX
    obtain ⟨t, ht⟩ := hpK
    have : p ^ 2 ∣ K * p := ⟨t, by rw [ht]; ring⟩
    exact this.trans h1'
  · have h2' : K * p ∣ D0 * 2 ^ i := Dvd.dvd.mul_right hps _
    have h3' : K * p ∣ E * K * V := by
      have e : E * K * V = D0 * 2 ^ i - (D0 * 2 ^ i - E * K * V) := by omega
      rw [e]; exact Nat.dvd_sub h2' h1'
    have h3'' : K * p ∣ K * (E * V) := by
      have e : K * (E * V) = E * K * V := by ring
      rw [e]; exact h3'
    have hpEV : p ∣ E * V := Nat.dvd_of_mul_dvd_mul_left hK h3''
    rcases (hp.dvd_mul).1 hpEV with hpE | hpV
    · have := Nat.dvd_gcd hpK hpE
      rw [hKE] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · have := Nat.dvd_gcd hpK hpV
      rw [hKV] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- **Unified merge theorem.** `n = E · K · V` with `K = k · t`, pairwise coprime `E`, `K`, `V`.
The witness is `m = D₀ · 2^i - n = k · w` for some `i ≤ c`, certified by the unitary divisor
`k K V` of `m n`.  Each prime `p ∣ K` must be of one of three kinds:
* *low*: `p ∣ t` and `k p ∤ D₀ · 2^c` (the exponent of `p` in `m` is automatically that of `k`);
* *saturated*: `p ∤ t` and `k p ∣ D₀`;
* *critical*: `p ∤ t`, `p ∈ X` (a prime `> 2^c` dividing `n` once), handled by pigeonhole on `i`.
`E` is arbitrary. `k = K`, `t = 1` is `master_merge_E`. -/
theorem unified_merge {E k t V D0 : ℕ} (X : Finset ℕ) (c : ℕ) (hc : X.card ≤ c) (hk : 0 < k)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hXp : ∀ x ∈ X, x.Prime) (hXbig : ∀ x ∈ X, 2 ^ c < x)
    (hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ E * (k * t) * V)
    (hDd : D0 * 2 ^ c ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : k ∣ D0)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ D0 * 2 ^ c) ∨ (¬ p ∣ t ∧ (p ∈ X ∨ k * p ∣ D0)))
    (hcop : Nat.Coprime (D0 * 2 ^ c) V) (hsize : E * (k * t) * V < D0) :
    ∃ m : ℕ, 0 < m ∧ m + E * (k * t) * V ∣ sigma 1 (m * (E * (k * t) * V)) := by
  set n := E * (k * t) * V with hn
  have huniq : ∀ x ∈ X, ∀ i j : ℕ, i < j → j ≤ c →
      x ^ 2 ∣ D0 * 2 ^ i - n → x ^ 2 ∣ D0 * 2 ^ j - n → False := by
    intro x hx i j hij hjc hi hj
    have hxp := hXp x hx
    have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle_i : n < D0 * 2 ^ i := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ h2i)
    have e2 : (2 : ℕ) ^ j = 2 ^ i * 2 ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    have h2d : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
    have hdiff : D0 * 2 ^ j - n = (D0 * 2 ^ i - n) + D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
      have : D0 * 2 ^ j = D0 * 2 ^ i + D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
        rw [e2]
        have : 2 ^ (j - i) = 1 + (2 ^ (j - i) - 1) := by omega
        nth_rewrite 1 [this]; ring
      omega
    have h3 : x ^ 2 ∣ D0 * 2 ^ i * (2 ^ (j - i) - 1) := by
      rw [hdiff] at hj
      exact (Nat.dvd_add_right hi).1 hj
    have hlt : 2 ^ (j - i) - 1 < x := by
      have : 2 ^ (j - i) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hXbig x hx
      omega
    have hpos : 0 < 2 ^ (j - i) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcop' : Nat.Coprime (x ^ 2) (2 ^ (j - i) - 1) :=
      Nat.Coprime.pow_left _ ((hxp.coprime_iff_not_dvd).2
        (fun h => by have := Nat.le_of_dvd hpos h; omega))
    have h4 : x ^ 2 ∣ D0 * 2 ^ i := hcop'.dvd_of_dvd_mul_right h3
    have h5 : x ^ 2 ∣ n := by
      have e : n = D0 * 2 ^ i - (D0 * 2 ^ i - n) := by omega
      rw [e]; exact Nat.dvd_sub h4 hi
    exact hXn x hx h5
  have hgood : ∃ i, i ≤ c ∧ ∀ x ∈ X, ¬ x ^ 2 ∣ D0 * 2 ^ i - n := by
    by_contra hno
    have hall : ∀ i ∈ Finset.range (c + 1), ∃ x, x ∈ X ∧ x ^ 2 ∣ D0 * 2 ^ i - n := by
      intro i hi
      by_contra h
      apply hno
      refine ⟨i, by simpa [Nat.lt_succ_iff] using hi, ?_⟩
      intro x hx hbad
      exact h ⟨x, hx, hbad⟩
    choose! f hf using hall
    have hcard : (Finset.range (c + 1)).card ≤ X.card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
      intro i hi j hj hij
      have hi' := (hf i (Finset.mem_coe.1 hi))
      have hj' := (hf j (Finset.mem_coe.1 hj))
      have hic : i ≤ c := by simpa [Nat.lt_succ_iff] using Finset.mem_coe.1 hi
      have hjc : j ≤ c := by simpa [Nat.lt_succ_iff] using Finset.mem_coe.1 hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact huniq (f i) hi'.1 i j h hjc hi'.2 (hij ▸ hj'.2)
      · exact huniq (f j) hj'.1 j i h hic hj'.2 (hij ▸ hi'.2)
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨i, hic, hi⟩ := hgood
  have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hdvd_i : D0 * 2 ^ i ∣ D0 * 2 ^ c :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 hic)
  set D := D0 * 2 ^ i with hD
  have hlt : n < D := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ h2i)
  have hkn : k ∣ n := ⟨E * t * V, by rw [hn]; ring⟩
  obtain ⟨w, hw⟩ : k ∣ D - n := Nat.dvd_sub (Dvd.dvd.mul_right hkD _) hkn
  refine ⟨D - n, by omega, ?_⟩
  have hDV : Nat.Coprime D V := Nat.Coprime.coprime_dvd_left hdvd_i hcop
  have hmV : Nat.Coprime (D - n) V := by
    have e : D - n + E * (k * t) * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - n) V (E * (k * t)), e]
    exact hDV
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have cwK : Nat.Coprime w (k * t) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have h1' : k * p ∣ D - n := by rw [hw]; exact Nat.mul_dvd_mul_left k hpw
    rcases hprimes p hp hpK with ⟨hpt, hlow⟩ | ⟨hpt, hpX | hps⟩
    · -- low: k p ∣ n, hence k p ∣ D
      apply hlow
      obtain ⟨u, hu⟩ := hpt
      have hkpn : k * p ∣ n := ⟨E * u * V, by rw [hn, hu]; ring⟩
      have e : D = (D - n) + n := by omega
      have : k * p ∣ D := by rw [e]; exact Nat.dvd_add h1' hkpn
      exact this.trans hdvd_i
    · -- critical
      apply hi p hpX
      have hpk : p ∣ k := by
        rcases (hp.dvd_mul).1 hpK with h | h
        · exact h
        · exact absurd h hpt
      obtain ⟨u, hu⟩ := hpk
      have : p ^ 2 ∣ k * p := ⟨u, by rw [hu]; ring⟩
      exact this.trans h1'
    · -- saturated
      have h2' : k * p ∣ D := Dvd.dvd.mul_right hps _
      have h3' : k * p ∣ k * (E * t * V) := by
        have e : k * (E * t * V) = D - (D - n) := by
          have : k * (E * t * V) = n := by rw [hn]; ring
          omega
        rw [e]; exact Nat.dvd_sub h2' h1'
      have hpETV : p ∣ E * t * V := Nat.dvd_of_mul_dvd_mul_left hk h3'
      rcases (hp.dvd_mul).1 hpETV with hpEt | hpV
      · rcases (hp.dvd_mul).1 hpEt with hpE | hpt'
        · have := Nat.dvd_gcd hpK hpE
          rw [hKE] at this
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
        · exact hpt hpt'
      · have := Nat.dvd_gcd hpK hpV
        rw [hKV] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have ckE : Nat.Coprime k E := Nat.Coprime.coprime_mul_right hKE
  have ckV : Nat.Coprime k V := Nat.Coprime.coprime_mul_right hKV
  have cwk : Nat.Coprime w k := Nat.Coprime.coprime_mul_right_right cwK
  have key : (D - n) * n = k * (k * t) * V * (E * w) := by rw [hw, hn]; ring
  have c1 : Nat.Coprime (k * (k * t) * V) (E * w) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right ckE cwk.symm)
        (Nat.Coprime.mul_right hKE cwK.symm))
      (Nat.Coprime.mul_right hVE cwV.symm)
  have c2 : Nat.Coprime (k * (k * t)) V := Nat.Coprime.mul_left ckV hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, show D - n + n = D by omega]
  exact (hdvd_i.trans hDd).mul_right _

/-- **Unified merge theorem, general option set.** As `unified_merge`, but the options are
`D₀ · h` for `h` in a finite set `H` of divisors of `L` (instead of `2^i`, `i ≤ c`), with more
options than critical primes and no critical prime dividing a difference of two options.
`n = E · K · V` with `K = k · t`, pairwise coprime `E`, `K`, `V`.
The witness is `m = D₀ · h - n = k · w` for some `h ∈ H`, certified by the unitary divisor
`k K V` of `m n`.  Each prime `p ∣ K` must be of one of three kinds:
* *low*: `p ∣ t` and `k p ∤ D₀ · 2^c` (the exponent of `p` in `m` is automatically that of `k`);
* *saturated*: `p ∤ t` and `k p ∣ D₀`;
* *critical*: `p ∤ t`, `p ∈ X` (a prime `> 2^c` dividing `n` once), handled by pigeonhole on `i`.
`E` is arbitrary. `k = K`, `t = 1` is `master_merge_E`. -/
theorem unified_merge_H {E k t V D0 L : ℕ} (X H : Finset ℕ) (hc : X.card < H.card) (hk : 0 < k)
    (hHL : ∀ h ∈ H, h ∣ L) (hHpos : ∀ h ∈ H, 0 < h)
    (hHX : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → ¬ x ∣ h' - h)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hXp : ∀ x ∈ X, x.Prime)
    (hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ E * (k * t) * V)
    (hDd : D0 * L ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : k ∣ D0)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ D0 * L) ∨ (¬ p ∣ t ∧ (p ∈ X ∨ k * p ∣ D0)))
    (hcop : Nat.Coprime (D0 * L) V) (hsize : E * (k * t) * V < D0) :
    ∃ m : ℕ, 0 < m ∧ m + E * (k * t) * V ∣ sigma 1 (m * (E * (k * t) * V)) := by
  set n := E * (k * t) * V with hn
  have huniq : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' →
      x ^ 2 ∣ D0 * h - n → x ^ 2 ∣ D0 * h' - n → False := by
    intro x hx h hh h' hh' hlt hi hj
    have hxp := hXp x hx
    have hle_i : n < D0 * h := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ (hHpos h hh))
    have hdiff : D0 * h' - n = (D0 * h - n) + D0 * (h' - h) := by
      have : D0 * h' = D0 * h + D0 * (h' - h) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have h3 : x ^ 2 ∣ D0 * (h' - h) := by
      rw [hdiff] at hj
      exact (Nat.dvd_add_right hi).1 hj
    have hcop' : Nat.Coprime (x ^ 2) (h' - h) :=
      Nat.Coprime.pow_left _ ((hxp.coprime_iff_not_dvd).2 (hHX x hx h hh h' hh' hlt))
    have h4 : x ^ 2 ∣ D0 := hcop'.dvd_of_dvd_mul_right h3
    have h5 : x ^ 2 ∣ n := by
      have e : n = D0 * h - (D0 * h - n) := by omega
      rw [e]; exact Nat.dvd_sub (Dvd.dvd.mul_right h4 _) hi
    exact hXn x hx h5
  have hgood : ∃ h ∈ H, ∀ x ∈ X, ¬ x ^ 2 ∣ D0 * h - n := by
    by_contra hno
    have hall : ∀ h ∈ H, ∃ x, x ∈ X ∧ x ^ 2 ∣ D0 * h - n := by
      intro h hh
      by_contra hcon
      apply hno
      refine ⟨h, hh, ?_⟩
      intro x hx hbad
      exact hcon ⟨x, hx, hbad⟩
    choose! f hf using hall
    have hcard : H.card ≤ X.card := by
      refine Finset.card_le_card_of_injOn f (fun h hh => (hf h hh).1) ?_
      intro h hh h' hh' hEq
      have hi' := hf h (Finset.mem_coe.1 hh)
      have hj' := hf h' (Finset.mem_coe.1 hh')
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact huniq (f h) hi'.1 h (Finset.mem_coe.1 hh) h' (Finset.mem_coe.1 hh') hl hi'.2
          (hEq ▸ hj'.2)
      · exact huniq (f h') hj'.1 h' (Finset.mem_coe.1 hh') h (Finset.mem_coe.1 hh) hl hj'.2
          (hEq ▸ hi'.2)
    omega
  obtain ⟨h0, hh0, hi⟩ := hgood
  have hdvd_i : D0 * h0 ∣ D0 * L := Nat.mul_dvd_mul_left _ (hHL h0 hh0)
  set D := D0 * h0 with hD
  have hlt : n < D := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ (hHpos h0 hh0))
  have hkn : k ∣ n := ⟨E * t * V, by rw [hn]; ring⟩
  obtain ⟨w, hw⟩ : k ∣ D - n := Nat.dvd_sub (Dvd.dvd.mul_right hkD _) hkn
  refine ⟨D - n, by omega, ?_⟩
  have hDV : Nat.Coprime D V := Nat.Coprime.coprime_dvd_left hdvd_i hcop
  have hmV : Nat.Coprime (D - n) V := by
    have e : D - n + E * (k * t) * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - n) V (E * (k * t)), e]
    exact hDV
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have cwK : Nat.Coprime w (k * t) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have h1' : k * p ∣ D - n := by rw [hw]; exact Nat.mul_dvd_mul_left k hpw
    rcases hprimes p hp hpK with ⟨hpt, hlow⟩ | ⟨hpt, hpX | hps⟩
    · -- low: k p ∣ n, hence k p ∣ D
      apply hlow
      obtain ⟨u, hu⟩ := hpt
      have hkpn : k * p ∣ n := ⟨E * u * V, by rw [hn, hu]; ring⟩
      have e : D = (D - n) + n := by omega
      have : k * p ∣ D := by rw [e]; exact Nat.dvd_add h1' hkpn
      exact this.trans hdvd_i
    · -- critical
      apply hi p hpX
      have hpk : p ∣ k := by
        rcases (hp.dvd_mul).1 hpK with h | h
        · exact h
        · exact absurd h hpt
      obtain ⟨u, hu⟩ := hpk
      have : p ^ 2 ∣ k * p := ⟨u, by rw [hu]; ring⟩
      exact this.trans h1'
    · -- saturated
      have h2' : k * p ∣ D := Dvd.dvd.mul_right hps _
      have h3' : k * p ∣ k * (E * t * V) := by
        have e : k * (E * t * V) = D - (D - n) := by
          have : k * (E * t * V) = n := by rw [hn]; ring
          omega
        rw [e]; exact Nat.dvd_sub h2' h1'
      have hpETV : p ∣ E * t * V := Nat.dvd_of_mul_dvd_mul_left hk h3'
      rcases (hp.dvd_mul).1 hpETV with hpEt | hpV
      · rcases (hp.dvd_mul).1 hpEt with hpE | hpt'
        · have := Nat.dvd_gcd hpK hpE
          rw [hKE] at this
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
        · exact hpt hpt'
      · have := Nat.dvd_gcd hpK hpV
        rw [hKV] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have ckE : Nat.Coprime k E := Nat.Coprime.coprime_mul_right hKE
  have ckV : Nat.Coprime k V := Nat.Coprime.coprime_mul_right hKV
  have cwk : Nat.Coprime w k := Nat.Coprime.coprime_mul_right_right cwK
  have key : (D - n) * n = k * (k * t) * V * (E * w) := by rw [hw, hn]; ring
  have c1 : Nat.Coprime (k * (k * t) * V) (E * w) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right ckE cwk.symm)
        (Nat.Coprime.mul_right hKE cwK.symm))
      (Nat.Coprime.mul_right hVE cwV.symm)
  have c2 : Nat.Coprime (k * (k * t)) V := Nat.Coprime.mul_left ckV hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, show D - n + n = D by omega]
  exact (hdvd_i.trans hDd).mul_right _

/-- **Unified merge theorem with boost.** As `unified_merge_H`, but `D₀ · L` only needs to
divide `τ · σ(k K) σ(V)`, provided `τ ∣ σ(E w)` for the cofactor `w` of every option (for
instance `E w ≡ -1 (mod τ)` with `τ ∣ 24`, by the pairing lemma). In detail: as `unified_merge`, but the options are
`D₀ · h` for `h` in a finite set `H` of divisors of `L` (instead of `2^i`, `i ≤ c`), with more
options than critical primes and no critical prime dividing a difference of two options.
`n = E · K · V` with `K = k · t`, pairwise coprime `E`, `K`, `V`.
The witness is `m = D₀ · h - n = k · w` for some `h ∈ H`, certified by the unitary divisor
`k K V` of `m n`.  Each prime `p ∣ K` must be of one of three kinds:
* *low*: `p ∣ t` and `k p ∤ D₀ · 2^c` (the exponent of `p` in `m` is automatically that of `k`);
* *saturated*: `p ∤ t` and `k p ∣ D₀`;
* *critical*: `p ∤ t`, `p ∈ X` (a prime `> 2^c` dividing `n` once), handled by pigeonhole on `i`.
`E` is arbitrary. `k = K`, `t = 1` is `master_merge_E`. -/
theorem unified_merge_boost {E k t V D0 L τ : ℕ} (X H : Finset ℕ) (hc : X.card < H.card) (hk : 0 < k)
    (hHL : ∀ h ∈ H, h ∣ L) (hHpos : ∀ h ∈ H, 0 < h)
    (hHX : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → ¬ x ∣ h' - h)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hXp : ∀ x ∈ X, x.Prime)
    (hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ E * (k * t) * V)
    (hDd : D0 * L ∣ τ * (sigma 1 (k * (k * t)) * sigma 1 V)) (hkD : k ∣ D0)
    (hτ : ∀ h ∈ H, ∀ w, D0 * h - E * (k * t) * V = k * w → τ ∣ sigma 1 (E * w))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ D0 * L) ∨ (¬ p ∣ t ∧ (p ∈ X ∨ k * p ∣ D0)))
    (hcop : Nat.Coprime (D0 * L) V) (hsize : E * (k * t) * V < D0) :
    ∃ m : ℕ, 0 < m ∧ m + E * (k * t) * V ∣ sigma 1 (m * (E * (k * t) * V)) := by
  set n := E * (k * t) * V with hn
  have huniq : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' →
      x ^ 2 ∣ D0 * h - n → x ^ 2 ∣ D0 * h' - n → False := by
    intro x hx h hh h' hh' hlt hi hj
    have hxp := hXp x hx
    have hle_i : n < D0 * h := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ (hHpos h hh))
    have hdiff : D0 * h' - n = (D0 * h - n) + D0 * (h' - h) := by
      have : D0 * h' = D0 * h + D0 * (h' - h) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have h3 : x ^ 2 ∣ D0 * (h' - h) := by
      rw [hdiff] at hj
      exact (Nat.dvd_add_right hi).1 hj
    have hcop' : Nat.Coprime (x ^ 2) (h' - h) :=
      Nat.Coprime.pow_left _ ((hxp.coprime_iff_not_dvd).2 (hHX x hx h hh h' hh' hlt))
    have h4 : x ^ 2 ∣ D0 := hcop'.dvd_of_dvd_mul_right h3
    have h5 : x ^ 2 ∣ n := by
      have e : n = D0 * h - (D0 * h - n) := by omega
      rw [e]; exact Nat.dvd_sub (Dvd.dvd.mul_right h4 _) hi
    exact hXn x hx h5
  have hgood : ∃ h ∈ H, ∀ x ∈ X, ¬ x ^ 2 ∣ D0 * h - n := by
    by_contra hno
    have hall : ∀ h ∈ H, ∃ x, x ∈ X ∧ x ^ 2 ∣ D0 * h - n := by
      intro h hh
      by_contra hcon
      apply hno
      refine ⟨h, hh, ?_⟩
      intro x hx hbad
      exact hcon ⟨x, hx, hbad⟩
    choose! f hf using hall
    have hcard : H.card ≤ X.card := by
      refine Finset.card_le_card_of_injOn f (fun h hh => (hf h hh).1) ?_
      intro h hh h' hh' hEq
      have hi' := hf h (Finset.mem_coe.1 hh)
      have hj' := hf h' (Finset.mem_coe.1 hh')
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact huniq (f h) hi'.1 h (Finset.mem_coe.1 hh) h' (Finset.mem_coe.1 hh') hl hi'.2
          (hEq ▸ hj'.2)
      · exact huniq (f h') hj'.1 h' (Finset.mem_coe.1 hh') h (Finset.mem_coe.1 hh) hl hj'.2
          (hEq ▸ hi'.2)
    omega
  obtain ⟨h0, hh0, hi⟩ := hgood
  have hdvd_i : D0 * h0 ∣ D0 * L := Nat.mul_dvd_mul_left _ (hHL h0 hh0)
  set D := D0 * h0 with hD
  have hlt : n < D := lt_of_lt_of_le hsize (Nat.le_mul_of_pos_right _ (hHpos h0 hh0))
  have hkn : k ∣ n := ⟨E * t * V, by rw [hn]; ring⟩
  obtain ⟨w, hw⟩ : k ∣ D - n := Nat.dvd_sub (Dvd.dvd.mul_right hkD _) hkn
  refine ⟨D - n, by omega, ?_⟩
  have hDV : Nat.Coprime D V := Nat.Coprime.coprime_dvd_left hdvd_i hcop
  have hmV : Nat.Coprime (D - n) V := by
    have e : D - n + E * (k * t) * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - n) V (E * (k * t)), e]
    exact hDV
  have cwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have cwK : Nat.Coprime w (k * t) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have h1' : k * p ∣ D - n := by rw [hw]; exact Nat.mul_dvd_mul_left k hpw
    rcases hprimes p hp hpK with ⟨hpt, hlow⟩ | ⟨hpt, hpX | hps⟩
    · -- low: k p ∣ n, hence k p ∣ D
      apply hlow
      obtain ⟨u, hu⟩ := hpt
      have hkpn : k * p ∣ n := ⟨E * u * V, by rw [hn, hu]; ring⟩
      have e : D = (D - n) + n := by omega
      have : k * p ∣ D := by rw [e]; exact Nat.dvd_add h1' hkpn
      exact this.trans hdvd_i
    · -- critical
      apply hi p hpX
      have hpk : p ∣ k := by
        rcases (hp.dvd_mul).1 hpK with h | h
        · exact h
        · exact absurd h hpt
      obtain ⟨u, hu⟩ := hpk
      have : p ^ 2 ∣ k * p := ⟨u, by rw [hu]; ring⟩
      exact this.trans h1'
    · -- saturated
      have h2' : k * p ∣ D := Dvd.dvd.mul_right hps _
      have h3' : k * p ∣ k * (E * t * V) := by
        have e : k * (E * t * V) = D - (D - n) := by
          have : k * (E * t * V) = n := by rw [hn]; ring
          omega
        rw [e]; exact Nat.dvd_sub h2' h1'
      have hpETV : p ∣ E * t * V := Nat.dvd_of_mul_dvd_mul_left hk h3'
      rcases (hp.dvd_mul).1 hpETV with hpEt | hpV
      · rcases (hp.dvd_mul).1 hpEt with hpE | hpt'
        · have := Nat.dvd_gcd hpK hpE
          rw [hKE] at this
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
        · exact hpt hpt'
      · have := Nat.dvd_gcd hpK hpV
        rw [hKV] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have ckE : Nat.Coprime k E := Nat.Coprime.coprime_mul_right hKE
  have ckV : Nat.Coprime k V := Nat.Coprime.coprime_mul_right hKV
  have cwk : Nat.Coprime w k := Nat.Coprime.coprime_mul_right_right cwK
  have key : (D - n) * n = k * (k * t) * V * (E * w) := by rw [hw, hn]; ring
  have c1 : Nat.Coprime (k * (k * t) * V) (E * w) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right ckE cwk.symm)
        (Nat.Coprime.mul_right hKE cwK.symm))
      (Nat.Coprime.mul_right hVE cwV.symm)
  have c2 : Nat.Coprime (k * (k * t)) V := Nat.Coprime.mul_left ckV hKV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, show D - n + n = D by omega]
  have hτw : τ ∣ sigma 1 (E * w) := hτ h0 hh0 w hw
  have h2 : τ * (sigma 1 (k * (k * t)) * sigma 1 V) ∣
      sigma 1 (k * (k * t)) * sigma 1 V * sigma 1 (E * w) := by
    obtain ⟨u, hu⟩ := hτw
    exact ⟨u, by rw [hu]; ring⟩
  exact (hdvd_i.trans hDd).trans h2

lemma sigma_prime_pow_pred {l : ℕ} (hl : l.Prime) (K : ℕ) :
    sigma 1 (l ^ K) * (l - 1) + 1 = l ^ (K + 1) := by
  rw [sigma_one_apply_prime_pow hl]
  have h := geom_sum_mul_add (l - 1) (K + 1)
  have hl1 : l - 1 + 1 = l := by have := hl.two_le; omega
  rw [hl1] at h
  exact h

/-- **Exact merge theorem** (Lemma D in general form). `n = E · ℓ^a · K · V`, `K = k t`,
`ℓ` a prime not dividing `E K V` (`a = 0` is allowed: then `ℓ` is a new prime).
Let `D' ∣ σ(k K) σ(V)` and let `ℓ^c` be the exact power of `ℓ` dividing `D' + (ℓ - 1) n`.
With `D = σ(ℓ^(a+c)) D'`, if every prime of `K` is low or saturated for `D`, `gcd(D, V) = 1`
and `n < D`, then `m = D - n` is a witness (`m = ℓ^c k w`). -/
theorem exact_merge {E l a c k t V D' : ℕ} (hl : l.Prime) (hk : 0 < k)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ k * t) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ sigma 1 (k * (k * t)) * sigma 1 V) (hkD : k ∣ D')
    (hval1 : l ^ c ∣ D' + (l - 1) * (E * l ^ a * (k * t) * V))
    (hval2 : ¬ l ^ (c + 1) ∣ D' + (l - 1) * (E * l ^ a * (k * t) * V))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ sigma 1 (l ^ (a + c)) * D') ∨
      (¬ p ∣ t ∧ k * p ∣ sigma 1 (l ^ (a + c)) * D'))
    (hcop : Nat.Coprime (sigma 1 (l ^ (a + c)) * D') V)
    (hsize : E * l ^ a * (k * t) * V < sigma 1 (l ^ (a + c)) * D') :
    ∃ m : ℕ, 0 < m ∧
      m + E * l ^ a * (k * t) * V ∣ sigma 1 (m * (E * l ^ a * (k * t) * V)) := by
  set n := E * l ^ a * (k * t) * V with hn
  set T := sigma 1 (l ^ (a + c)) with hT
  set D := T * D' with hD
  have hl2 := hl.two_le
  have hTeq : T * (l - 1) + 1 = l ^ (a + c + 1) := sigma_prime_pow_pred hl (a + c)
  -- (ℓ - 1) m + (D' + (ℓ - 1) n) = ℓ^(a+c+1) D'
  have hmain : (l - 1) * (D - n) + (D' + (l - 1) * n) = l ^ (a + c + 1) * D' := by
    have hle : (l - 1) * n ≤ (l - 1) * D := Nat.mul_le_mul_left _ hsize.le
    have e1 : (l - 1) * (D - n) = (l - 1) * D - (l - 1) * n := Nat.mul_sub _ _ _
    have e2 : (l - 1) * D + D' = l ^ (a + c + 1) * D' := by
      rw [← hTeq, hD]; ring
    omega
  have clc : ∀ j, Nat.Coprime (l ^ j) (l - 1) := fun j =>
    Nat.Coprime.pow_left _ ((hl.coprime_iff_not_dvd).2
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  have hpow1 : l ^ c ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hpow2 : l ^ (c + 1) ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hlm : l ^ c ∣ D - n := by
    have : l ^ c ∣ (l - 1) * (D - n) := by
      rw [← hmain] at hpow1
      exact (Nat.dvd_add_left hval1).1 hpow1
    exact (clc c).dvd_of_dvd_mul_left this
  have hlm' : ¬ l ^ (c + 1) ∣ D - n := by
    intro h
    apply hval2
    rw [← hmain] at hpow2
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left h _)).1 hpow2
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
    isMultiplicative_sigma.map_mul_of_coprime c3, show D - n + n = D by omega, hD]
  exact (Nat.mul_dvd_mul_left T hDd).mul_right _

/-- **Exact merge theorem with boost.** As `exact_merge`, but `D'` only needs to divide
`τ · σ(k K) σ(V)` when `τ ∣ σ(E w)` for the cofactor `w` (for instance `E w ≡ -1 (mod τ)`,
`τ ∣ 24`, by the pairing lemma). Original statement: `n = E · ℓ^a · K · V`, `K = k t`,
`ℓ` a prime not dividing `E K V` (`a = 0` is allowed: then `ℓ` is a new prime).
Let `D' ∣ σ(k K) σ(V)` and let `ℓ^c` be the exact power of `ℓ` dividing `D' + (ℓ - 1) n`.
With `D = σ(ℓ^(a+c)) D'`, if every prime of `K` is low or saturated for `D`, `gcd(D, V) = 1`
and `n < D`, then `m = D - n` is a witness (`m = ℓ^c k w`). -/
theorem exact_merge_boost {E l a c k t V D' τ : ℕ} (hl : l.Prime) (hk : 0 < k)
    (hlE : ¬ l ∣ E) (hlK : ¬ l ∣ k * t) (hlV : ¬ l ∣ V)
    (hKV : Nat.Coprime (k * t) V) (hKE : Nat.Coprime (k * t) E) (hVE : Nat.Coprime V E)
    (hDd : D' ∣ τ * (sigma 1 (k * (k * t)) * sigma 1 V)) (hkD : k ∣ D')
    (hτ : ∀ w, sigma 1 (l ^ (a + c)) * D' - E * l ^ a * (k * t) * V = l ^ c * k * w →
      τ ∣ sigma 1 (E * w))
    (hval1 : l ^ c ∣ D' + (l - 1) * (E * l ^ a * (k * t) * V))
    (hval2 : ¬ l ^ (c + 1) ∣ D' + (l - 1) * (E * l ^ a * (k * t) * V))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ k * t →
      (p ∣ t ∧ ¬ k * p ∣ sigma 1 (l ^ (a + c)) * D') ∨
      (¬ p ∣ t ∧ k * p ∣ sigma 1 (l ^ (a + c)) * D'))
    (hcop : Nat.Coprime (sigma 1 (l ^ (a + c)) * D') V)
    (hsize : E * l ^ a * (k * t) * V < sigma 1 (l ^ (a + c)) * D') :
    ∃ m : ℕ, 0 < m ∧
      m + E * l ^ a * (k * t) * V ∣ sigma 1 (m * (E * l ^ a * (k * t) * V)) := by
  set n := E * l ^ a * (k * t) * V with hn
  set T := sigma 1 (l ^ (a + c)) with hT
  set D := T * D' with hD
  have hl2 := hl.two_le
  have hTeq : T * (l - 1) + 1 = l ^ (a + c + 1) := sigma_prime_pow_pred hl (a + c)
  -- (ℓ - 1) m + (D' + (ℓ - 1) n) = ℓ^(a+c+1) D'
  have hmain : (l - 1) * (D - n) + (D' + (l - 1) * n) = l ^ (a + c + 1) * D' := by
    have hle : (l - 1) * n ≤ (l - 1) * D := Nat.mul_le_mul_left _ hsize.le
    have e1 : (l - 1) * (D - n) = (l - 1) * D - (l - 1) * n := Nat.mul_sub _ _ _
    have e2 : (l - 1) * D + D' = l ^ (a + c + 1) * D' := by
      rw [← hTeq, hD]; ring
    omega
  have clc : ∀ j, Nat.Coprime (l ^ j) (l - 1) := fun j =>
    Nat.Coprime.pow_left _ ((hl.coprime_iff_not_dvd).2
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  have hpow1 : l ^ c ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hpow2 : l ^ (c + 1) ∣ l ^ (a + c + 1) * D' :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow l (by omega)) _
  have hlm : l ^ c ∣ D - n := by
    have : l ^ c ∣ (l - 1) * (D - n) := by
      rw [← hmain] at hpow1
      exact (Nat.dvd_add_left hval1).1 hpow1
    exact (clc c).dvd_of_dvd_mul_left this
  have hlm' : ¬ l ^ (c + 1) ∣ D - n := by
    intro h
    apply hval2
    rw [← hmain] at hpow2
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left h _)).1 hpow2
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
    isMultiplicative_sigma.map_mul_of_coprime c3, show D - n + n = D by omega, hD]
  have hτw : τ ∣ sigma 1 (E * w) := hτ w hw
  have h1 : T * D' ∣ T * (τ * (sigma 1 (k * (k * t)) * sigma 1 V)) := Nat.mul_dvd_mul_left T hDd
  have h2 : T * (τ * (sigma 1 (k * (k * t)) * sigma 1 V)) ∣
      T * (sigma 1 (k * (k * t)) * sigma 1 V) * sigma 1 (E * w) := by
    obtain ⟨u, hu⟩ := hτw
    exact ⟨u, by rw [hu]; ring⟩
  exact h1.trans h2

end A248008

#print axioms A248008.saturated_merge
#print axioms A248008.saturated_merge_crit
#print axioms A248008.master_merge
#print axioms A248008.master_merge_E
#print axioms A248008.unified_merge
#print axioms A248008.exact_merge
#print axioms A248008.exact_merge_boost
#print axioms A248008.unified_merge_H
#print axioms A248008.unified_merge_boost
