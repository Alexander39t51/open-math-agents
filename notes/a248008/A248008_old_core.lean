import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# OEIS A248008: partial results (kernel-checked)

Conjecture (Z.-W. Sun): for every `n ≥ 1` there is `m > 0` with `m + n ∣ σ(m n)`.

Proved here, with axioms `propext`, `Classical.choice` and `Quot.sound` only:
* Lemma A (`a248008_of_coprime_divisor`, `a248008_of_coprime_sigma`): a divisor `D > n` of
  `σ n` that is coprime to `n` gives `m = D - n`.
* The prime-witness lemma (`a248008_H2`), the unitary-divisor principle (`a248008_unitary`)
  and Family C (`a248008_familyC`).
* Lemma D, the merge-prime construction, for `ℓ = 2` (`a248008_lemmaD2`) and for every prime
  `ℓ` (`a248008_lemmaD`).
* Complete families: every `n = 2p` (`a248008_two_mul_prime`), every odd semiprime
  (`a248008_odd_semiprime`), every `n = 2^a p` with `p > 2^(2a+1)` (`a248008_two_pow_mul_prime`),
  every `n = ℓ^a p` with `p > ℓ^(2a+1)` (`a248008_prime_pow_mul_prime`),
  every `n = 3 · 2^a p` with `p > 4^(a+1)` (`a248008_three_two_pow_mul_prime`),
  the general large-prime theorem `a248008_large_prime` (`n = ℓ^a p R` with `p` large and
  `ℓ^(v_ℓ(Bp+1)) ≥ R`), and the complete families `n = 4p` (`a248008_four_mul_prime`) and `n = 6p`
  (`a248008_six_mul_prime`).
-/

open ArithmeticFunction

theorem a248008_of_coprime_divisor {n D : ℕ} (hD : n < D) (hc : Nat.Coprime D n)
    (hd : D ∣ sigma 1 n) : ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨D - n, by omega, ?_⟩
  have hm : Nat.Coprime (D - n) n := by
    rw [← Nat.coprime_add_self_left, Nat.sub_add_cancel hD.le]; exact hc
  rw [isMultiplicative_sigma.map_mul_of_coprime hm, Nat.sub_add_cancel hD.le]
  exact hd.mul_left _

theorem a248008_of_coprime_sigma {n : ℕ} (hn : 1 < n) (hc : Nat.Coprime (sigma 1 n) n) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine a248008_of_coprime_divisor ?_ hc dvd_rfl
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.2 (by omega)
  have hn' : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  rw [sigma_one_apply, ← Finset.sum_erase_add _ _ hn']
  have : 0 < ∑ i ∈ n.divisors.erase n, i :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Finset.mem_erase.2 ⟨by omega, h1⟩, one_pos⟩
  omega

theorem a248008_H2 : ∀ n p : ℕ, 1 ≤ n → p.Prime → ¬ p ∣ n → p + n ∣ (n - 1) * sigma 1 n →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  intro n p hn hp hpn hd
  refine ⟨p, hp.pos, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd).2 hpn),
    sigma_one_apply, hp.sum_divisors]
  have e : (p + 1) * sigma 1 n = (p + n) * sigma 1 n - (n - 1) * sigma 1 n := by
    rw [← Nat.sub_mul]; congr 1; omega
  rw [e]
  exact Nat.dvd_sub (dvd_mul_right _ _) hd

theorem a248008_unitary {m n U : ℕ} (hU : U ∣ m * n) (hc : Nat.Coprime U (m * n / U))
    (hd : m + n ∣ sigma 1 U) : m + n ∣ sigma 1 (m * n) := by
  have e : m * n = U * (m * n / U) := (Nat.mul_div_cancel' hU).symm
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc]
  exact hd.mul_right _

theorem a248008_familyC {n q e D W : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hD : n < D) (hDd : D ∣ sigma 1 n * sigma 1 (q ^ e)) (hW : D - n = q ^ e * W)
    (hWc : Nat.Coprime W (q * n)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  refine ⟨D - n, by omega, ?_⟩
  have hqe : Nat.Coprime (q ^ e) n := Nat.Coprime.pow_left _ ((hq.coprime_iff_not_dvd).2 hqn)
  have hWn : Nat.Coprime W n := Nat.Coprime.coprime_mul_left_right hWc
  have hWq : Nat.Coprime W (q ^ e) := Nat.Coprime.pow_right _ (Nat.Coprime.coprime_mul_right_right hWc)
  have key : (D - n) * n = (n * q ^ e) * W := by rw [hW]; ring
  rw [key, isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.mul_left hWn.symm hWq.symm),
    isMultiplicative_sigma.map_mul_of_coprime hqe.symm, Nat.sub_add_cancel hD.le]
  exact hDd.mul_right _

theorem a248008_lemmaD2 {a N c u : ℕ} (hN : Odd N) (hN1 : 1 < N) (hcop : Nat.Coprime N (sigma 1 N))
    (hu : Odd u) (hcu : sigma 1 N + 2 ^ a * N = 2 ^ c * u)
    (ht : Nat.Coprime (2 ^ (a + c + 1) - 1) N) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * N ∣ sigma 1 (m * (2 ^ a * N)) := by
  set S := sigma 1 N with hS
  have hN0 : 0 < N := hN.pos
  have hSN : N < S := by
    rw [hS, sigma_one_apply]
    have hsub : ({1, N} : Finset ℕ) ⊆ N.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.2 hN0.ne'
      · exact Nat.mem_divisors_self _ hN0.ne'
    have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [Finset.sum_pair (by omega)] at this
    omega
  have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  -- u < 2^(a+1) S, so w := 2^(a+1) S - u is positive and odd
  have hu_lt : u < 2 ^ (a + 1) * S := by
    have hle : u ≤ S + 2 ^ a * N := by
      have : u ≤ 2 ^ c * u := Nat.le_mul_of_pos_left u (by positivity)
      omega
    have : S + 2 ^ a * N < 2 ^ (a + 1) * S := by
      rw [pow_succ]; nlinarith [hSN, h2a]
    omega
  set w := 2 ^ (a + 1) * S - u with hw
  have hwodd : Odd w := by
    have he : Even (2 ^ (a + 1) * S) := by rw [pow_succ]; exact ⟨2 ^ a * S, by ring⟩
    exact Nat.Even.sub_odd hu_lt.le he hu
  set t := 2 ^ (a + c + 1) - 1 with htdef
  have hm : t * S - 2 ^ a * N = 2 ^ c * w := by
    have e1 : t * S = 2 ^ (a + c + 1) * S - S := by rw [htdef, Nat.sub_mul, one_mul]
    have e2 : 2 ^ (a + c + 1) * S = 2 ^ c * (2 ^ (a + 1) * S) := by ring
    rw [hw, Nat.mul_sub, ← e2, e1, ← hcu]; omega
  refine ⟨t * S - 2 ^ a * N, ?_, ?_⟩
  · rw [hm]; exact Nat.mul_pos (by positivity) hwodd.pos
  -- coprimality facts
  have hNodd2 : Nat.Coprime (2 ^ (a + c)) N := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hN)
  have hwodd2 : Nat.Coprime (2 ^ (a + c)) w := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hwodd)
  have hwN : Nat.Coprime w N := by
    -- 2^c w ≡ t S (mod N)
    have hm' : 2 ^ c * w + 2 ^ a * N = t * S := by
      have : 2 ^ a * N ≤ t * S := by
        have : 1 ≤ 2 ^ c * w := Nat.mul_pos (by positivity) hwodd.pos
        omega
      omega
    have h1 : Nat.Coprime (t * S) N := Nat.Coprime.mul_left ht hcop.symm
    have h2 : Nat.Coprime (2 ^ c * w) N := by
      rw [← Nat.coprime_add_mul_right_left _ _ (2 ^ a), hm']; exact h1
    exact Nat.Coprime.coprime_mul_left h2
  have key : (t * S - 2 ^ a * N) * (2 ^ a * N) = 2 ^ (a + c) * N * w := by rw [hm]; ring
  have hsum : t * S - 2 ^ a * N + 2 ^ a * N = mersenne (a + c + 1) * S := by
    rw [hm]
    have : 2 ^ c * w + 2 ^ a * N = t * S := by
      have : 1 ≤ 2 ^ c * w := Nat.mul_pos (by positivity) hwodd.pos
      omega
    rw [this]; rfl
  have hs2 : ∀ k, sigma 1 (2 ^ k) = mersenne (k + 1) := fun k => by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]; simp [mersenne]
  rw [hsum, key, isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left hwodd2 hwN.symm),
    isMultiplicative_sigma.map_mul_of_coprime hNodd2, hs2]
  exact ⟨sigma 1 w, by rw [hS]⟩

lemma sigma_prime_pow_mul_pred {l : ℕ} (hl : l.Prime) (K : ℕ) :
    sigma 1 (l ^ K) * (l - 1) = l ^ (K + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hl]
  have h := geom_sum_mul (l : ℤ) (K + 1)
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hp : 1 ≤ l ^ (K + 1) := Nat.one_le_pow _ _ hl.pos
  zify [hl1, hp]
  push_cast
  exact h

theorem a248008_lemmaD {l a c u V R : ℕ} (hl : l.Prime) (hlV : ¬ l ∣ V) (hlR : ¬ l ∣ R)
    (hVR : Nat.Coprime V R) (hV : Nat.Coprime V (sigma 1 V)) (hlu : ¬ l ∣ u)
    (hcu : sigma 1 V + (l - 1) * (l ^ a * V * R) = l ^ c * u)
    (hsV : Nat.Coprime (sigma 1 (l ^ (a + c))) V)
    (hpos : l ^ a * V * R < sigma 1 (l ^ (a + c)) * sigma 1 V) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * V * R ∣ sigma 1 (m * (l ^ a * V * R)) := by
  set n := l ^ a * V * R with hn
  set S := sigma 1 V
  set T := sigma 1 (l ^ (a + c))
  set m := T * S - n with hm
  refine ⟨m, by omega, ?_⟩
  have hl1 : 1 ≤ l - 1 := by have := hl.two_le; omega
  -- (l - 1) m = l^(a+c+1) S - l^c u = l^c (l^(a+1) S - u)
  have hTl : T * (l - 1) = l ^ (a + c + 1) - 1 := sigma_prime_pow_mul_pred hl _
  have key : m * (l - 1) = l ^ c * (l ^ (a + 1) * S - u) := by
    have h1 : m * (l - 1) = T * (l - 1) * S - (l - 1) * n := by
      rw [hm, Nat.sub_mul]; ring_nf
    have hlc : 1 ≤ l ^ (a + c + 1) := Nat.one_le_pow _ _ hl.pos
    have h2 : T * (l - 1) * S = l ^ (a + c + 1) * S - S := by
      rw [hTl, Nat.sub_mul, one_mul]
    have h3 : l ^ (a + c + 1) * S = l ^ c * (l ^ (a + 1) * S) := by ring
    rw [h1, h2, Nat.mul_sub, ← h3, ← hcu]
    omega
  have hmpos : 0 < m := by omega
  have hX : 0 < l ^ (a + 1) * S - u := by
    have h0 : 0 < m * (l - 1) := Nat.mul_pos hmpos (by omega)
    rw [key] at h0
    exact Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0)
  have hlX : ¬ l ∣ l ^ (a + 1) * S - u := by
    intro h
    have h1 : l ∣ l ^ (a + 1) * S := dvd_mul_of_dvd_left (dvd_pow_self l (by omega)) _
    have hu : u = l ^ (a + 1) * S - (l ^ (a + 1) * S - u) := by omega
    exact hlu (hu ▸ Nat.dvd_sub h1 h)
  have hcop1 : Nat.Coprime l (l - 1) := by
    rw [Nat.coprime_comm]; exact (Nat.coprime_self_sub_left hl.one_lt.le).2 (Nat.coprime_one_left l)
  obtain ⟨w, hw⟩ : l ^ c ∣ m :=
    (Nat.Coprime.pow_left c hcop1).dvd_of_dvd_mul_right ⟨_, key⟩
  have hwX : w * (l - 1) = l ^ (a + 1) * S - u := by
    have : l ^ c * (w * (l - 1)) = l ^ c * (l ^ (a + 1) * S - u) := by rw [← key, hw]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos c) this
  have hlw : ¬ l ∣ w := fun h => hlX (hwX ▸ dvd_mul_of_dvd_left h _)
  have hsum : m + n = T * S := by omega
  have hmV : Nat.Coprime m V := by
    have h1 : Nat.Coprime (m + (l ^ a * R) * V) V := by
      have : m + (l ^ a * R) * V = T * S := by rw [← hsum, hn]; ring
      rw [this]; exact Nat.Coprime.mul_left hsV hV.symm
    exact (Nat.coprime_add_mul_right_left _ _ _).1 h1
  have hwV : Nat.Coprime w V := by rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have hlwR : Nat.Coprime l (w * R) :=
    Nat.Coprime.mul_right ((hl.coprime_iff_not_dvd).2 hlw) ((hl.coprime_iff_not_dvd).2 hlR)
  have hlV' : Nat.Coprime (l ^ (a + c)) V :=
    Nat.Coprime.pow_left _ ((hl.coprime_iff_not_dvd).2 hlV)
  have hVwR : Nat.Coprime V (w * R) := Nat.Coprime.mul_right hwV.symm hVR
  have hprod : m * n = l ^ (a + c) * V * (w * R) := by rw [hw, hn]; ring
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hlwR) hVwR),
    isMultiplicative_sigma.map_mul_of_coprime hlV', hsum]
  exact Dvd.intro _ rfl

theorem a248008_two_mul_prime {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * p ∣ sigma 1 (m * (2 * p)) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact ⟨3, by norm_num, by decide⟩
  by_cases h7 : p = 7
  · subst h7; exact ⟨10, by norm_num, by decide⟩
  by_cases h3 : p = 3
  · subst h3; exact ⟨22, by norm_num, by decide⟩
  have hp3 : 5 ≤ p := by
    have := hp.two_le; rcases hodd with ⟨k, hk⟩
    have : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  obtain ⟨c, u, hu, hcu⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * p + 1) (by omega)
  have hsig : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hcop : Nat.Coprime p (sigma 1 p) := by
    rw [hsig]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
  have ht : Nat.Coprime (2 ^ (1 + c + 1) - 1) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨k, hk⟩
    -- p k + 1 = 2^(c+2) and 2^c u = 3p + 1, so (p k + 1) u = 12 p + 4
    have e1 : p * k + 1 = 2 ^ (c + 2) := by
      have : 1 ≤ 2 ^ (1 + c + 1) := Nat.one_le_two_pow
      rw [show 1 + c + 1 = c + 2 by ring] at hk this; omega
    have e2 : (p * k + 1) * u = 12 * p + 4 := by
      rw [e1, pow_add]; nlinarith [hcu]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at e1; have := Nat.one_lt_two_pow (n := c + 2) (by omega); omega
      · exact h
    have hu1 : 1 ≤ u := hu.pos
    have hk12 : k ≤ 12 := by
      by_contra h; push Not at h
      have : (p * 13 + 1) * 1 ≤ (p * k + 1) * u := Nat.mul_le_mul (by nlinarith) hu1
      omega
    have hu12 : u ≤ 12 := by
      by_contra h; push Not at h
      have : (p * 1 + 1) * 13 ≤ (p * k + 1) * u := Nat.mul_le_mul (by nlinarith) h
      omega
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu
    interval_cases k <;> interval_cases u <;> omega
  obtain ⟨m, hm, hd⟩ := a248008_lemmaD2 (a := 1) (N := p) (c := c) (u := u) hodd
    (by omega) hcop hu (by rw [hsig, ← hcu]; ring) ht
  exact ⟨m, hm, by simpa [pow_one] using hd⟩

lemma semi_core (p q t u r : ℤ) (c : ℕ) (hp3 : 3 ≤ p) (hpq : p < q)
    (hpprime : Prime p) (hcop : IsCoprime (p ^ c) q)
    (ht : q + 1 = p * t) (hX : q * (p ^ 2 - p + 1) + 1 = p ^ c * u)
    (hr : q * r + 1 = p ^ (c + 2)) (hlu : ¬ p ∣ u) (hc : 2 ≤ c) :
    p = 3 ∧ q = 5 := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  have hp0 : 0 < p := by omega
  -- p ∣ t + 1
  have hp2 : p ^ 2 ∣ q * (p ^ 2 - p + 1) + 1 := by
    rw [hX, pow_add]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hq : q = p * t - 1 := by linarith
  have e1 : q * (p ^ 2 - p + 1) + 1 = p * (t * (p ^ 2 - p + 1) - p + 1) := by rw [hq]; ring
  have hpt : p ∣ t * (p ^ 2 - p + 1) - p + 1 := by
    rw [e1] at hp2; nth_rw 1 [sq] at hp2; exact (mul_dvd_mul_iff_left hp0.ne').1 hp2
  have htp : p ∣ t + 1 := by
    have : t + 1 = (t * (p ^ 2 - p + 1) - p + 1) - p * (t * p - t - 1) := by ring
    rw [this]; exact dvd_sub hpt (dvd_mul_right _ _)
  obtain ⟨s, hs⟩ := htp
  -- r = p^2 - p + 1 + i p^c and u + q i = p^2
  have hdiv : p ^ (d + 2) ∣ q * (r - (p ^ 2 - p + 1)) := by
    have : q * (r - (p ^ 2 - p + 1)) = (q * r + 1) - (q * (p ^ 2 - p + 1) + 1) := by ring
    rw [this, hr, hX]
    exact dvd_sub (pow_dvd_pow p (by omega)) (dvd_mul_right _ _)
  obtain ⟨i, hi⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hpc : p ^ (d + 2) ≠ 0 := pow_ne_zero _ hp0.ne'
  have hui : u + q * i = p ^ 2 := by
    have h1 : p ^ (d + 2) * (u + q * i) = p ^ (d + 2) * p ^ 2 := by
      have : r = p ^ 2 - p + 1 + p ^ (d + 2) * i := by linarith
      rw [mul_add, ← hX, ← pow_add]; rw [this] at hr; rw [← hr]; ring_nf
    exact mul_left_cancel₀ hpc h1
  have hq0 : 0 < q := by linarith
  have hpow2 : p ^ 2 ≤ p ^ (d + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  -- i ≥ 1
  have hi1 : 1 ≤ i := by
    by_contra hneg; push Not at hneg
    rcases (show i = 0 ∨ i < 0 by omega) with h0 | hlt
    · apply hlu; rw [show u = p ^ 2 by rw [h0] at hui; linarith]; exact dvd_pow_self p (by norm_num)
    · have hu : p ^ 2 + q ≤ u := by nlinarith
      have : p ^ 2 * (p ^ 2 + q) ≤ p ^ (d + 2) * u := by
        apply mul_le_mul hpow2 hu (by positivity) (by positivity)
      nlinarith
  have hu1 : 1 ≤ u := by
    by_contra h; push Not at h
    have : u ≤ 0 := by omega
    have : p ^ (d + 2) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    nlinarith [mul_pos hq0 (show (0:ℤ) < p ^ 2 - p + 1 by nlinarith)]
  have hqle : q ≤ p ^ 2 - 1 := by nlinarith
  have ht0 : 0 < t := by nlinarith
  have hs1 : s = 1 := by
    have : 1 ≤ s := by nlinarith
    by_contra hne
    have : 2 ≤ s := by omega
    nlinarith
  have htv : t = p - 1 := by rw [hs1] at hs; linarith
  have hq' : q = p ^ 2 - p - 1 := by linear_combination ht + p * htv
  have hi1' : i = 1 := by
    by_contra hne
    have : 2 ≤ i := by omega
    nlinarith
  have hu' : u = p + 1 := by rw [hi1', hq'] at hui; linarith
  -- p^d (p + 1) = (p - 1)^2
  have key : p ^ d * (p + 1) = (p - 1) ^ 2 := by
    have h1 : p ^ 2 * (p ^ d * (p + 1)) = p ^ 2 * (p - 1) ^ 2 := by
      have := hX; rw [hq', hu'] at this
      rw [pow_add] at this; nlinarith [this]
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0.ne') h1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at key
    have : p = 3 := by nlinarith
    exact ⟨this, by rw [hq', this]; norm_num⟩
  · exfalso
    have : p ∣ (p - 1) ^ 2 := by rw [← key]; exact dvd_mul_of_dvd_left (dvd_pow_self p hd.ne') _
    have : p ∣ 1 := by
      have e : (1 : ℤ) = (p - 1) ^ 2 - p * (p - 2) := by ring
      rw [e]; exact dvd_sub this (dvd_mul_right _ _)
    have := Int.le_of_dvd (by norm_num) this
    omega

lemma semi_core1 (p q t r : ℤ) (hp3 : 3 ≤ p) (hp4 : p ≠ 4) (hpq : p < q) (hq : Prime q)
    (ht : q + 1 = p * t) (hr : q * r + 1 = p ^ 3) : False := by
  have hfac : q * r = (p - 1) * (p ^ 2 + p + 1) := by linear_combination hr
  rcases hq.dvd_or_dvd ⟨r, hfac.symm⟩ with h | h
  · have := Int.le_of_dvd (by linarith) h; linarith
  obtain ⟨s, hs⟩ := h
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by nlinarith
  have hsp : p ∣ s + 1 := by
    have : s + 1 = p * (t * s) - p * (p + 1) := by linear_combination s * ht + hs
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := hsp
  have hw0 : 0 < w := by nlinarith
  have hsge : p - 1 ≤ s := by nlinarith
  have ht2 : 2 ≤ t := by nlinarith
  have hq' : 2 * p - 1 ≤ q := by nlinarith
  have hp4' : p ≤ 4 := by nlinarith
  have hp3' : p = 3 := by omega
  subst hp3'
  have : q ≤ 13 := by nlinarith
  have : s ≤ 2 := by nlinarith
  interval_cases s <;> omega

lemma sigma_ge_self {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

theorem a248008_odd_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hpq : p < q) : ∃ m : ℕ, 0 < m ∧ m + p * q ∣ sigma 1 (m * (p * q)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq2 : q ≠ 2 := by omega
  by_cases h35 : p = 3 ∧ q = 5
  · obtain ⟨rfl, rfl⟩ := h35; exact ⟨9, by norm_num, by decide⟩
  have hsq : sigma 1 q = q + 1 := by rw [sigma_one_apply, hq.sum_divisors]
  have hsp : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  have hpnq : ¬ p ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h; omega
  by_cases hdiv : p ∣ q + 1
  · obtain ⟨c, u, hlu, hXu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := q + 1 + (p - 1) * (p * q)) (by omega) p hp.ne_one
    have hsV : Nat.Coprime (sigma 1 (p ^ (1 + c))) q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      rintro ⟨r0, hr0⟩
      have hT := sigma_prime_pow_mul_pred hp (1 + c)
      have hqr : q * (r0 * (p - 1)) + 1 = p ^ (c + 2) := by
        have h1 : 1 ≤ p ^ (1 + c + 1) := Nat.one_le_pow _ _ hp.pos
        rw [← mul_assoc, ← hr0, hT, show 1 + c + 1 = c + 2 by ring]
        rw [show 1 + c + 1 = c + 2 by ring] at h1; omega
      obtain ⟨t, ht⟩ := hdiv
      have hX : (q : ℤ) * ((p : ℤ) ^ 2 - p + 1) + 1 = (p : ℤ) ^ c * u := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hXu
        push_cast [show 1 ≤ p by omega] at this
        linear_combination this
      have htZ : (q : ℤ) + 1 = p * t := by exact_mod_cast ht
      have hrZ : (q : ℤ) * ((r0 * (p - 1) : ℕ) : ℤ) + 1 = (p : ℤ) ^ (c + 2) := by exact_mod_cast hqr
      have hluZ : ¬ (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hlu
      rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with h0 | h1 | h2
      · subst h0
        apply hlu
        rw [pow_zero, one_mul] at hXu
        rw [← hXu, ht]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      · subst h1
        exact semi_core1 p q t _ (by exact_mod_cast hp3) (by
          intro h; have : p = 4 := by exact_mod_cast h
          exact absurd (this ▸ hp) (by decide)) (by exact_mod_cast hpq)
          (Nat.prime_iff_prime_int.mp hq) htZ (by simpa using hrZ)
      · have hcop : IsCoprime ((p : ℤ) ^ c) (q : ℤ) := by
          rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]; exact Nat.Coprime.pow_left c hpq'
        obtain ⟨h3, h5⟩ := semi_core p q t u _ c (by exact_mod_cast hp3) (by exact_mod_cast hpq)
          (Nat.prime_iff_prime_int.mp hp) hcop htZ hX hrZ hluZ h2
        exact h35 ⟨by exact_mod_cast h3, by exact_mod_cast h5⟩
    have hpos : p ^ 1 * q * 1 < sigma 1 (p ^ (1 + c)) * sigma 1 q := by
      have h1 : p ≤ sigma 1 (p ^ (1 + c)) := by
        have := sigma_ge_self (n := p ^ (1 + c)) (by positivity)
        have : p ≤ p ^ (1 + c) := Nat.le_self_pow (by omega) p
        omega
      rw [hsq]; nlinarith
    obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := p) (a := 1) (c := c) (u := u) (V := q) (R := 1)
      hp hpnq (by simpa using hp.ne_one) (Nat.coprime_one_right q)
      (by rw [hsq]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right q)) hlu
      (by rw [hsq, ← hXu]; ring) (by rwa [add_comm 1 c, add_comm c 1] at hsV ⊢) hpos
    exact ⟨m, hm, by simpa using hd⟩
  · -- Lemma A with D = σ(p q) = (p + 1)(q + 1)
    have hsig : sigma 1 (p * q) = (p + 1) * (q + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hpq', hsp, hsq]
    have hqp1 : ¬ q ∣ p + 1 := fun h => by
      have := Nat.le_of_dvd (by omega) h
      have : p + 1 ≠ q := by
        intro e; rcases hp.eq_two_or_odd' with h | h
        · omega
        · have : Even (p + 1) := h.add_one; rw [e] at this
          exact (Nat.not_even_iff_odd.2 (hq.odd_of_ne_two hq2)) this
      omega
    have hc : Nat.Coprime ((p + 1) * (q + 1)) (p * q) := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_right
        · exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left p)
        · exact (Nat.Coprime.symm ((hq.coprime_iff_not_dvd).2 hqp1))
      · apply Nat.Coprime.mul_right
        · exact (Nat.Coprime.symm ((hp.coprime_iff_not_dvd).2 hdiv))
        · exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left q)
    exact a248008_of_coprime_divisor (by nlinarith) hc (by rw [hsig])

lemma twopow_core (p k u A C : ℤ) (hA : 2 ≤ A) (hC : 1 ≤ C) (hp : 3 ≤ p)
    (hCA : C ≤ A ∨ 2 * A ≤ C) (hu : Odd u) (hk : 0 ≤ k)
    (h1 : p * k + 1 = 2 * A * C) (h2 : C * u = (A + 1) * p + 1) : p < 2 * A ^ 2 := by
  have hu0 : 0 < u := by nlinarith
  rcases hCA with hle | hge
  · -- p ≤ p k = 2 A C - 1 ≤ 2 A^2 - 1
    have hk1 : 1 ≤ k := by
      rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
      · subst h; nlinarith
      · exact h
    nlinarith
  · -- u < p, and p (k u - 2A(A+1)) = 2A - u
    by_contra hcon; push Not at hcon
    have hup : u < p := by nlinarith
    have key : p * (k * u - 2 * A * (A + 1)) = 2 * A - u := by
      have : (p * k + 1) * u = 2 * A * ((A + 1) * p + 1) := by rw [h1, ← h2]; ring
      linear_combination this
    rcases lt_trichotomy (k * u) (2 * A * (A + 1)) with hlt | heq | hgt
    · have : p ≤ u - 2 * A := by nlinarith
      nlinarith
    · rw [heq, sub_self, mul_zero] at key
      obtain ⟨w, hw⟩ := hu
      omega
    · have : p ≤ 2 * A - u := by nlinarith
      nlinarith

theorem a248008_two_pow_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hbig : 2 ^ (2 * a + 1) < p) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  have hp3 : 3 ≤ p := by
    have : 2 ^ 3 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨c, u, hu, hcu⟩ := Nat.exists_eq_two_pow_mul_odd (n := sigma 1 p + 2 ^ a * p)
    (by have := hp.pos; positivity)
  have hsig : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hcop : Nat.Coprime p (sigma 1 p) := by
    rw [hsig]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
  have ht : Nat.Coprime (2 ^ (a + c + 1) - 1) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨k, hk⟩
    have hA : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hpow : 2 ^ (a + c + 1) = 2 * 2 ^ a * 2 ^ c := by ring
    have h1 : p * k + 1 = 2 * 2 ^ a * 2 ^ c := by
      have : 1 ≤ 2 ^ (a + c + 1) := Nat.one_le_two_pow
      omega
    have h2 : 2 ^ c * u = (2 ^ a + 1) * p + 1 := by rw [← hcu, hsig]; ring
    have hCA : 2 ^ c ≤ 2 ^ a ∨ 2 * 2 ^ a ≤ 2 ^ c := by
      rcases le_or_gt c a with h | h
      · exact Or.inl (Nat.pow_le_pow_right (by norm_num) h)
      · right
        calc 2 * 2 ^ a = 2 ^ (a + 1) := by ring
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) h
    have := twopow_core p k u (2 ^ a) (2 ^ c) (by exact_mod_cast hA)
      (by exact_mod_cast Nat.one_le_two_pow) (by exact_mod_cast hp3)
      (by rcases hCA with h | h <;> [left; right] <;> exact_mod_cast h)
      (by exact_mod_cast hu) (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hb : (2 : ℤ) ^ (2 * a + 1) = 2 * (2 ^ a) ^ 2 := by ring
    have h3 : (p : ℤ) < 2 ^ (2 * a + 1) := by rw [hb]; exact this
    have h4 : p < 2 ^ (2 * a + 1) := by exact_mod_cast h3
    omega
  exact a248008_lemmaD2 hodd (by omega) hcop hu hcu ht

lemma lpow_core (p k u L A C : ℤ) (hL : 2 ≤ L) (hA : L ≤ A) (hC : 1 ≤ C) (hp : 2 ≤ p)
    (hCA : C ≤ A ∨ L * A ≤ C) (hu : ¬ L ∣ u) (hk : 0 ≤ k)
    (h1 : p * k + 1 = L * A * C) (h2 : C * u = (A * (L - 1) + 1) * p + 1) :
    p < L * A ^ 2 := by
  have hB : 0 < A * (L - 1) + 1 := by nlinarith
  have hLA : 4 ≤ L * A := by nlinarith
  have hu0 : 0 < u := by
    have : 0 < C * u := by nlinarith [mul_pos hB (by linarith : (0:ℤ) < p)]
    exact pos_of_mul_pos_right this (by linarith)
  rcases hCA with hle | hge
  · have hk1 : 1 ≤ k := by
      rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
      · subst h
        have : 4 ≤ L * A * C := by nlinarith
        linarith
      · exact h
    have e1 : p ≤ p * k := by nlinarith
    have e2 : L * A * C ≤ L * A * A := mul_le_mul_of_nonneg_left hle (by linarith)
    nlinarith
  · by_contra hcon; push Not at hcon
    have hup : u < p := by nlinarith
    have key : p * (k * u - L * A * (A * (L - 1) + 1)) = L * A - u := by
      have : (p * k + 1) * u = L * A * ((A * (L - 1) + 1) * p + 1) := by rw [h1, ← h2]; ring
      linear_combination this
    rcases lt_trichotomy (k * u) (L * A * (A * (L - 1) + 1)) with hlt | heq | hgt
    · have : p ≤ u - L * A := by nlinarith
      nlinarith
    · rw [heq, sub_self, mul_zero] at key
      exact hu ⟨A, by linarith⟩
    · have : p ≤ L * A - u := by nlinarith
      nlinarith

theorem a248008_prime_pow_mul_prime {l a p : ℕ} (hl : l.Prime) (ha : 1 ≤ a) (hp : p.Prime)
    (hbig : l ^ (2 * a + 1) < p) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * p ∣ sigma 1 (m * (l ^ a * p)) := by
  have hl2 : 2 ≤ l := hl.two_le
  have hla : l ≤ l ^ a := Nat.le_self_pow (by omega) l
  have hlp : l < p := by
    have : l ≤ l ^ (2 * a + 1) := Nat.le_self_pow (by omega) l
    omega
  have hlnp : ¬ l ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hl hp).1 h; omega
  have hsig : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  obtain ⟨c, u, hlu, hcu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := sigma 1 p + (l - 1) * (l ^ a * p * 1)) (by rw [hsig]; omega) l hl.ne_one
  have hsV : Nat.Coprime (sigma 1 (l ^ (a + c))) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨r0, hr0⟩
    have hT := sigma_prime_pow_mul_pred hl (a + c)
    have h1 : p * (r0 * (l - 1)) + 1 = l * l ^ a * l ^ c := by
      have : 1 ≤ l ^ (a + c + 1) := Nat.one_le_pow _ _ hl.pos
      have e : l ^ (a + c + 1) = l * l ^ a * l ^ c := by ring
      rw [← mul_assoc, ← hr0, hT]; omega
    have h2 : l ^ c * u = (l ^ a * (l - 1) + 1) * p + 1 := by
      rw [← hcu, hsig]; ring
    have hCA : l ^ c ≤ l ^ a ∨ l * l ^ a ≤ l ^ c := by
      rcases le_or_gt c a with h | h
      · exact Or.inl (Nat.pow_le_pow_right hl.pos h)
      · right
        calc l * l ^ a = l ^ (a + 1) := by ring
          _ ≤ l ^ c := Nat.pow_le_pow_right hl.pos h
    have hl1 : 1 ≤ l := by omega
    have := lpow_core p (r0 * (l - 1) : ℕ) u l (l ^ a) (l ^ c) (by exact_mod_cast hl2)
      (by exact_mod_cast hla) (by exact_mod_cast Nat.one_le_pow _ _ hl.pos)
      (by exact_mod_cast hp.two_le)
      (by rcases hCA with h | h <;> [left; right] <;> exact_mod_cast h)
      (by exact_mod_cast hlu) (by positivity) (by exact_mod_cast h1)
      (by have := congrArg (fun x : ℕ => (x : ℤ)) h2; push_cast [hl1] at this; linear_combination this)
    have hb : (l : ℤ) ^ (2 * a + 1) = l * (l ^ a) ^ 2 := by ring
    have h3 : (p : ℤ) < l ^ (2 * a + 1) := by rw [hb]; exact this
    have h4 : p < l ^ (2 * a + 1) := by exact_mod_cast h3
    omega
  have hpos : l ^ a * p * 1 < sigma 1 (l ^ (a + c)) * sigma 1 p := by
    have : l ^ a ≤ sigma 1 (l ^ (a + c)) := by
      rw [sigma_one_apply_prime_pow hl]
      exact le_trans (Nat.pow_le_pow_right hl.pos (by omega : a ≤ a + c))
        (Finset.single_le_sum (f := fun k => l ^ k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega)))
    rw [hsig]; nlinarith
  obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := l) (a := a) (c := c) (u := u) (V := p) (R := 1)
    hl hlnp (by simpa using hl.ne_one) (Nat.coprime_one_right p)
    (by rw [hsig]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)) hlu hcu hsV hpos
  exact ⟨m, hm, by simpa using hd⟩

/-- Integer core for `n = 3 · 2^a · p`. -/
lemma three_twopow_core (p k u A C : ℤ) (hA : 2 ≤ A) (hC : 1 ≤ C) (hp : 5 ≤ p)
    (hCA : C ≤ A ∨ C = 2 * A ∨ 4 * A ≤ C) (hu : Odd u) (hk : 0 ≤ k)
    (h1 : p * k + 1 = 2 * A * C) (h2 : C * u = (3 * A + 1) * p + 1) : p < 4 * A ^ 2 := by
  have hB : 0 < (3 * A + 1) * p + 1 := by nlinarith
  have hu0 : 0 < u := by
    have : 0 < C * u := by linarith
    exact pos_of_mul_pos_right this (by linarith)
  by_contra hcon; push Not at hcon
  rcases hCA with hle | hrest
  · have hk1 : 1 ≤ k := by
      rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
      · subst h; nlinarith
      · exact h
    have e1 : p ≤ p * k := by nlinarith
    have e2 : 2 * A * C ≤ 2 * A * A := mul_le_mul_of_nonneg_left hle (by linarith)
    nlinarith
  have hC2 : 2 * A ≤ C := by rcases hrest with h | h <;> linarith
  have hu2 : u < 2 * p := by
    have : 2 * A * u ≤ C * u := mul_le_mul_of_nonneg_right hC2 hu0.le
    nlinarith
  have key : p * (k * u - 2 * A * (3 * A + 1)) = 2 * A - u := by
    have : (p * k + 1) * u = 2 * A * ((3 * A + 1) * p + 1) := by rw [h1, ← h2]; ring
    linear_combination this
  rcases lt_trichotomy (k * u) (2 * A * (3 * A + 1)) with hlt | heq | hgt
  · have hge1 : 1 ≤ 2 * A * (3 * A + 1) - k * u := by linarith
    have hu' : u = p + 2 * A := by
      rcases (show 2 * A * (3 * A + 1) - k * u = 1 ∨ 2 ≤ 2 * A * (3 * A + 1) - k * u by omega)
        with h | h
      · have : p * (k * u - 2 * A * (3 * A + 1)) = -p := by
          rw [show k * u - 2 * A * (3 * A + 1) = -1 by linarith]; ring
        linarith
      · nlinarith
    rw [hu'] at h2
    rcases hrest with heqC | hge
    · rw [heqC] at h2
      nlinarith
    · nlinarith
  · rw [heq, sub_self, mul_zero] at key
    obtain ⟨w, hw⟩ := hu
    omega
  · have : p ≤ 2 * A - u := by nlinarith
    nlinarith


/-- **A248008 for `n = 2^a · p · 3` with `p > 4^(a+1)`** (`p` prime, `a ≥ 1`). -/
theorem a248008_three_two_pow_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hbig : 4 ^ (a + 1) < p) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p * 3 ∣ sigma 1 (m * (2 ^ a * p * 3)) := by
  have hA2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h4 : 4 ^ (a + 1) = 4 * (2 ^ a) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have hp5 : 5 ≤ p := by nlinarith
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hsig : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have h3p : ¬ 2 ∣ 3 := by decide
  have hp3 : Nat.Coprime p 3 := (Nat.coprime_primes hp (by norm_num)).2 (by omega)
  have h2p : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
  obtain ⟨c, u, hlu, hcu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := sigma 1 p + (2 - 1) * (2 ^ a * p * 3)) (by rw [hsig]; omega) 2 (by norm_num)
  have h2 : 2 ^ c * u = (3 * 2 ^ a + 1) * p + 1 := by rw [← hcu, hsig]; ring
  have huodd : Odd u := Nat.odd_iff.2 (by omega)
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      exfalso
      have : Odd ((3 * 2 ^ a + 1) * p) :=
        Odd.mul (by
          have : Even (3 * 2 ^ a) := by
            rw [show 3 * 2 ^ a = 2 * (3 * 2 ^ (a - 1)) by
              rw [← mul_assoc, mul_comm 2 3, mul_assoc, ← pow_succ']; congr 2; omega]
            exact even_two_mul _
          exact this.add_one) hodd
      rw [pow_zero, one_mul] at h2
      have hev : Even u := by rw [h2]; exact this.add_one
      exact (Nat.not_even_iff_odd.2 huodd) hev
    · exact h
  have hsV : Nat.Coprime (sigma 1 (2 ^ (a + c))) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨r0, hr0⟩
    have hT := sigma_prime_pow_mul_pred Nat.prime_two (a + c)
    have h1 : p * r0 + 1 = 2 * 2 ^ a * 2 ^ c := by
      have : 1 ≤ 2 ^ (a + c + 1) := Nat.one_le_two_pow
      have e : 2 ^ (a + c + 1) = 2 * 2 ^ a * 2 ^ c := by ring
      rw [hr0] at hT; simp at hT; omega
    have hCA : 2 ^ c ≤ 2 ^ a ∨ 2 ^ c = 2 * 2 ^ a ∨ 4 * 2 ^ a ≤ 2 ^ c := by
      rcases (show c ≤ a ∨ c = a + 1 ∨ a + 2 ≤ c by omega) with h | h | h
      · exact Or.inl (Nat.pow_le_pow_right (by norm_num) h)
      · right; left; rw [h]; ring
      · right; right
        calc 4 * 2 ^ a = 2 ^ (a + 2) := by ring
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) h
    have := three_twopow_core p r0 u (2 ^ a) (2 ^ c) (by exact_mod_cast hA2)
      (by exact_mod_cast Nat.one_le_two_pow) (by exact_mod_cast hp5)
      (by rcases hCA with h | h | h
          · left; exact_mod_cast h
          · right; left; exact_mod_cast h
          · right; right; exact_mod_cast h)
      (by exact_mod_cast huodd) (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2)
    have : p < 4 * (2 ^ a) ^ 2 := by exact_mod_cast this
    omega
  have hpos : 2 ^ a * p * 3 < sigma 1 (2 ^ (a + c)) * sigma 1 p := by
    have hT := sigma_prime_pow_mul_pred Nat.prime_two (a + c)
    simp at hT
    have hge : 2 ^ (a + 2) ≤ 2 ^ (a + c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
    rw [hsig]
    have hS : 4 * 2 ^ a ≤ sigma 1 (2 ^ (a + c)) + 1 := by omega
    have key := Nat.mul_le_mul_right (p + 1) hS
    have hAp : 2 * p ≤ 2 ^ a * p := Nat.mul_le_mul_right p hA2
    nlinarith [key, hAp]
  obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := 2) (a := a) (c := c) (u := u) (V := p) (R := 3)
    Nat.prime_two h2p h3p hp3
    (by rw [hsig]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)) hlu hcu hsV hpos
  exact ⟨m, hm, hd⟩


/-- **A248008 for every `n = 6p`** (`p` prime). -/
theorem a248008_six_mul_prime {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 6 * p ∣ sigma 1 (m * (6 * p)) := by
  by_cases hbig : 16 < p
  · obtain ⟨m, hm, hd⟩ := a248008_three_two_pow_mul_prime (a := 1) le_rfl hp (by norm_num; exact hbig)
    rw [show 2 ^ 1 * p * 3 = 6 * p by ring] at hd
    exact ⟨m, hm, hd⟩
  · push Not at hbig
    interval_cases p <;> norm_num at hp
    · exact ⟨18, by norm_num, by decide +kernel⟩
    · exact ⟨12, by norm_num, by decide +kernel⟩
    · exact ⟨18, by norm_num, by decide +kernel⟩
    · exact ⟨22, by norm_num, by decide +kernel⟩
    · exact ⟨12, by norm_num, by decide +kernel⟩
    · exact ⟨34, by norm_num, by decide +kernel⟩

/-- **A248008 for every `n = 4p`** (`p` prime). -/
theorem a248008_four_mul_prime {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 4 * p ∣ sigma 1 (m * (4 * p)) := by
  by_cases hbig : 32 < p
  · obtain ⟨m, hm, hd⟩ := a248008_two_pow_mul_prime (a := 2) (by norm_num) hp (by norm_num; exact hbig)
    rw [show 2 ^ 2 * p = 4 * p by ring] at hd
    exact ⟨m, hm, hd⟩
  · push Not at hbig
    interval_cases p <;> norm_num at hp
    · exact ⟨7, by norm_num, by decide +kernel⟩
    · exact ⟨18, by norm_num, by decide +kernel⟩
    · exact ⟨1, by norm_num, by decide +kernel⟩
    · exact ⟨2, by norm_num, by decide +kernel⟩
    · exact ⟨10, by norm_num, by decide +kernel⟩
    · exact ⟨18, by norm_num, by decide +kernel⟩
    · exact ⟨22, by norm_num, by decide +kernel⟩
    · exact ⟨8, by norm_num, by decide +kernel⟩
    · exact ⟨58, by norm_num, by decide +kernel⟩
    · exact ⟨24, by norm_num, by decide +kernel⟩
    · exact ⟨68, by norm_num, by decide +kernel⟩

/-- General integer core: `p k + 1 = L A C`, `C u = B p + 1`, `L ∤ u`, with `C ≤ A` or `L A ≤ C`,
force `p < L A (A + B)`. -/
lemma gen_core (p k u L A C B : ℤ) (hL : 2 ≤ L) (hA : 1 ≤ A) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hp : 1 ≤ p) (hCA : C ≤ A ∨ L * A ≤ C) (hu : ¬ L ∣ u) (hk : 0 ≤ k)
    (h1 : p * k + 1 = L * A * C) (h2 : C * u = B * p + 1) : p < L * A * (A + B) := by
  have hLA : 2 ≤ L * A := by nlinarith
  have hu0 : 0 < u := by
    have : 0 < C * u := by nlinarith
    exact pos_of_mul_pos_right this (by linarith)
  have hk1 : 1 ≤ k := by
    rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
    · subst h
      have : 2 ≤ L * A * C := by nlinarith
      linarith
    · exact h
  have hpk : p ≤ p * k := by nlinarith
  by_contra hcon; push Not at hcon
  rcases hCA with hle | hge
  · have e2 : L * A * C ≤ L * A * A := mul_le_mul_of_nonneg_left hle (by linarith)
    nlinarith
  · have key : p * (k * u - L * A * B) = L * A - u := by
      have : (p * k + 1) * u = L * A * (B * p + 1) := by rw [h1, mul_assoc, h2]
      linear_combination this
    rcases lt_trichotomy (k * u) (L * A * B) with hlt | heq | hgt
    · -- u = L A + p j with j ≥ 1, then C j < B, so p k + 1 = L A C < L A B
      set j := L * A * B - k * u with hj
      have hj1 : 1 ≤ j := by linarith
      have hu' : u = L * A + p * j := by linear_combination key
      have hCj : C * j < B := by
        have : p * (C * j - B) = 1 - L * A * C := by rw [hu'] at h2; linear_combination h2
        by_contra h; push Not at h
        have : 0 ≤ p * (C * j - B) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hCB : C < B := by nlinarith
      have : L * A * C < L * A * B := mul_lt_mul_of_pos_left hCB (by linarith)
      nlinarith
    · rw [heq, sub_self, mul_zero] at key
      exact hu ⟨A, by linarith⟩
    · have : p ≤ L * A - u := by nlinarith
      nlinarith


/-- **General large-prime theorem.** Let `ℓ ≠ p` be primes and `n = ℓ^a p R` with `ℓ ∤ R`,
`p ∤ R`. Write `σ(p) + (ℓ-1) n = ℓ^c u` with `ℓ ∤ u`. If `R ≤ ℓ^c` and
`p ≥ ℓ^(a+1) (ℓ^a + ℓ^a (ℓ-1) R + 1)`, then `m = σ(ℓ^(a+c)) (p+1) - n` is a witness. -/
theorem a248008_large_prime {l a R p c u : ℕ} (hl : l.Prime) (hp : p.Prime) (hlp : l ≠ p)
    (hlR : ¬ l ∣ R) (hpR : ¬ p ∣ R) (hR : 1 ≤ R) (hlu : ¬ l ∣ u)
    (hcu : sigma 1 p + (l - 1) * (l ^ a * p * R) = l ^ c * u) (hRc : R ≤ l ^ c)
    (hbig : l * l ^ a * (l ^ a + (l ^ a * (l - 1) * R + 1)) ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * p * R ∣ sigma 1 (m * (l ^ a * p * R)) := by
  have hl2 : 2 ≤ l := hl.two_le
  have hl1 : 1 ≤ l := by omega
  have hsig : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hlnp : ¬ l ∣ p := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 h)
  have hpR' : Nat.Coprime p R := (hp.coprime_iff_not_dvd).2 hpR
  have hsV : Nat.Coprime (sigma 1 (l ^ (a + c))) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    rintro ⟨r0, hr0⟩
    have hT := sigma_prime_pow_mul_pred hl (a + c)
    have h1 : p * (r0 * (l - 1)) + 1 = l * l ^ a * l ^ c := by
      have : 1 ≤ l ^ (a + c + 1) := Nat.one_le_pow _ _ hl.pos
      have e : l ^ (a + c + 1) = l * l ^ a * l ^ c := by ring
      rw [← mul_assoc, ← hr0, hT]; omega
    have h2 : l ^ c * u = (l ^ a * (l - 1) * R + 1) * p + 1 := by rw [← hcu, hsig]; ring
    have hCA : l ^ c ≤ l ^ a ∨ l * l ^ a ≤ l ^ c := by
      rcases le_or_gt c a with h | h
      · exact Or.inl (Nat.pow_le_pow_right hl.pos h)
      · right
        calc l * l ^ a = l ^ (a + 1) := by ring
          _ ≤ l ^ c := Nat.pow_le_pow_right hl.pos h
    have := gen_core p (r0 * (l - 1) : ℕ) u l (l ^ a) (l ^ c) (l ^ a * (l - 1) * R + 1 : ℕ)
      (by exact_mod_cast hl2) (by exact_mod_cast Nat.one_le_pow _ _ hl.pos)
      (by exact_mod_cast Nat.one_le_pow _ _ hl.pos)
      (by exact_mod_cast (show 1 ≤ l ^ a * (l - 1) * R + 1 by omega))
      (by exact_mod_cast hp.one_le)
      (by rcases hCA with h | h <;> [left; right] <;> exact_mod_cast h)
      (by exact_mod_cast hlu) (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2)
    have h3 : p < l * l ^ a * (l ^ a + (l ^ a * (l - 1) * R + 1)) := by exact_mod_cast this
    omega
  have hpos : l ^ a * p * R < sigma 1 (l ^ (a + c)) * sigma 1 p := by
    have h1 : l ^ a * R ≤ sigma 1 (l ^ (a + c)) := by
      have : l ^ a * R ≤ l ^ (a + c) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hRc
      have h2 : l ^ (a + c) ≤ sigma 1 (l ^ (a + c)) := by
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self _ (by positivity))
      omega
    rw [hsig]
    have := Nat.mul_le_mul_right (p + 1) h1
    have : 0 < l ^ a * R := by positivity
    nlinarith
  have hVs : Nat.Coprime p (sigma 1 p) := by
    rw [hsig]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
  exact a248008_lemmaD hl hlnp hlR hpR' hVs hlu hcu hsV hpos

/-- Lemma D′: Lemma D with `σ V` replaced by any divisor `s` of `σ V` coprime to `V`
(no condition `gcd(V, σ V) = 1`). -/
theorem a248008_lemmaD_div {l a c u V R s : ℕ} (hl : l.Prime) (hlV : ¬ l ∣ V) (hlR : ¬ l ∣ R)
    (hVR : Nat.Coprime V R) (hs : s ∣ sigma 1 V) (hV : Nat.Coprime V s) (hlu : ¬ l ∣ u)
    (hcu : s + (l - 1) * (l ^ a * V * R) = l ^ c * u)
    (hsV : Nat.Coprime (sigma 1 (l ^ (a + c))) V)
    (hpos : l ^ a * V * R < sigma 1 (l ^ (a + c)) * s) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * V * R ∣ sigma 1 (m * (l ^ a * V * R)) := by
  set n := l ^ a * V * R with hn
  set S := s
  set T := sigma 1 (l ^ (a + c))
  set m := T * S - n with hm
  refine ⟨m, by omega, ?_⟩
  have hl1 : 1 ≤ l - 1 := by have := hl.two_le; omega
  -- (l - 1) m = l^(a+c+1) S - l^c u = l^c (l^(a+1) S - u)
  have hTl : T * (l - 1) = l ^ (a + c + 1) - 1 := sigma_prime_pow_mul_pred hl _
  have key : m * (l - 1) = l ^ c * (l ^ (a + 1) * S - u) := by
    have h1 : m * (l - 1) = T * (l - 1) * S - (l - 1) * n := by
      rw [hm, Nat.sub_mul]; ring_nf
    have hlc : 1 ≤ l ^ (a + c + 1) := Nat.one_le_pow _ _ hl.pos
    have h2 : T * (l - 1) * S = l ^ (a + c + 1) * S - S := by
      rw [hTl, Nat.sub_mul, one_mul]
    have h3 : l ^ (a + c + 1) * S = l ^ c * (l ^ (a + 1) * S) := by ring
    rw [h1, h2, Nat.mul_sub, ← h3, ← hcu]
    omega
  have hmpos : 0 < m := by omega
  have hX : 0 < l ^ (a + 1) * S - u := by
    have h0 : 0 < m * (l - 1) := Nat.mul_pos hmpos (by omega)
    rw [key] at h0
    exact Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0)
  have hlX : ¬ l ∣ l ^ (a + 1) * S - u := by
    intro h
    have h1 : l ∣ l ^ (a + 1) * S := dvd_mul_of_dvd_left (dvd_pow_self l (by omega)) _
    have hu : u = l ^ (a + 1) * S - (l ^ (a + 1) * S - u) := by omega
    exact hlu (hu ▸ Nat.dvd_sub h1 h)
  have hcop1 : Nat.Coprime l (l - 1) := by
    rw [Nat.coprime_comm]; exact (Nat.coprime_self_sub_left hl.one_lt.le).2 (Nat.coprime_one_left l)
  obtain ⟨w, hw⟩ : l ^ c ∣ m :=
    (Nat.Coprime.pow_left c hcop1).dvd_of_dvd_mul_right ⟨_, key⟩
  have hwX : w * (l - 1) = l ^ (a + 1) * S - u := by
    have : l ^ c * (w * (l - 1)) = l ^ c * (l ^ (a + 1) * S - u) := by rw [← key, hw]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos c) this
  have hlw : ¬ l ∣ w := fun h => hlX (hwX ▸ dvd_mul_of_dvd_left h _)
  have hsum : m + n = T * S := by omega
  have hmV : Nat.Coprime m V := by
    have h1 : Nat.Coprime (m + (l ^ a * R) * V) V := by
      have : m + (l ^ a * R) * V = T * S := by rw [← hsum, hn]; ring
      rw [this]; exact Nat.Coprime.mul_left hsV hV.symm
    exact (Nat.coprime_add_mul_right_left _ _ _).1 h1
  have hwV : Nat.Coprime w V := by rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have hlwR : Nat.Coprime l (w * R) :=
    Nat.Coprime.mul_right ((hl.coprime_iff_not_dvd).2 hlw) ((hl.coprime_iff_not_dvd).2 hlR)
  have hlV' : Nat.Coprime (l ^ (a + c)) V :=
    Nat.Coprime.pow_left _ ((hl.coprime_iff_not_dvd).2 hlV)
  have hVwR : Nat.Coprime V (w * R) := Nat.Coprime.mul_right hwV.symm hVR
  have hprod : m * n = l ^ (a + c) * V * (w * R) := by rw [hw, hn]; ring
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hlwR) hVwR),
    isMultiplicative_sigma.map_mul_of_coprime hlV', hsum]
  obtain ⟨t, ht⟩ := hs
  rw [ht]; exact ⟨t * sigma 1 (w * R), by ring⟩

/-- **A248008 for `n = 2 q p`** with `q ≠ 2, 7` and `p ≥ q^2 (2q^2 - q + 1)` (primes). -/
theorem a248008_two_q_p {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hq2 : q ≠ 2) (hq7 : q ≠ 7)
    (hp7 : p ≠ 7) (hbig : q * q * (q + (q * (q - 1) * 2 + 1)) ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * q * p ∣ sigma 1 (m * (2 * q * p)) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpbig : q + 2 ≤ p := by
    have h3 : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
    have h4 : q * q ≤ q * q * (q + (q * (q - 1) * 2 + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hp2 : p ≠ 2 := by omega
  have hpq : p ≠ q := by omega
  have hsq : sigma 1 q = q + 1 := by rw [sigma_one_apply, hq.sum_divisors]
  have hsp : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hcqp : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (Ne.symm hpq)
  by_cases hdiv : q ∣ p + 1
  · -- large-prime theorem with ℓ = q, a = 1, R = 2
    obtain ⟨c, u, hlu, hcu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := sigma 1 p + (q - 1) * (q ^ 1 * p * 2)) (by rw [hsp]; omega) q hq.ne_one
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; exfalso; apply hlu
        rw [pow_zero, one_mul] at hcu; rw [← hcu, hsp]
        exact dvd_add hdiv (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (by simp) _) _) _)
      · exact h
    have hRc : 2 ≤ q ^ c := le_trans (by omega) (Nat.le_self_pow (by omega) q)
    obtain ⟨m, hm, hd⟩ := a248008_large_prime (l := q) (a := 1) (R := 2) hq hp (Ne.symm hpq)
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) (by norm_num) hlu hcu hRc
      (by simpa using hbig)
    exact ⟨m, hm, by rw [show 2 * q * p = q ^ 1 * p * 2 by ring]; exact hd⟩
  · -- Lemma D with ℓ = 2, a = 1, V = q p, R = 1, c = 1
    obtain ⟨i, hi⟩ := hq.odd_of_ne_two hq2
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
    have hsV : sigma 1 (q * p) = (q + 1) * (p + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcqp, hsq, hsp]
    have hpq1 : ¬ p ∣ q + 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hV : Nat.Coprime (q * p) (sigma 1 (q * p)) := by
      rw [hsV]
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_right
        · exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right q)
        · exact (hq.coprime_iff_not_dvd).2 hdiv
      · apply Nat.Coprime.mul_right
        · exact (hp.coprime_iff_not_dvd).2 hpq1
        · exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
    set u := 2 * (i + 1) * (j + 1) + q * p with hu
    have hcu : sigma 1 (q * p) + (2 - 1) * (2 ^ 1 * (q * p) * 1) = 2 ^ 1 * u := by
      rw [hsV, hu, hi, hj]; ring
    have hlu : ¬ 2 ∣ u := by
      rw [hu, hi, hj]; intro h
      have : 2 ∣ (2 * i + 1) * (2 * j + 1) := by
        have e : 2 * (i + 1) * (j + 1) + (2 * i + 1) * (2 * j + 1) =
          2 * ((i + 1) * (j + 1)) + (2 * i + 1) * (2 * j + 1) := by ring
        rw [e] at h; exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 h
      have ho : Odd ((2 * i + 1) * (2 * j + 1)) := Odd.mul ⟨i, rfl⟩ ⟨j, rfl⟩
      exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 this)
    have h7 : sigma 1 (2 ^ (1 + 1)) = 7 := by decide
    have hs7 : Nat.Coprime (sigma 1 (2 ^ (1 + 1))) (q * p) := by
      rw [h7]
      apply Nat.Coprime.mul_right
      · rw [Nat.coprime_primes (by norm_num) hq]; exact Ne.symm hq7
      · rw [Nat.coprime_primes (by norm_num) hp]; exact Ne.symm hp7
    have hpos : 2 ^ 1 * (q * p) * 1 < sigma 1 (2 ^ (1 + 1)) * sigma 1 (q * p) := by
      rw [h7, hsV]; nlinarith
    obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := 2) (a := 1) (c := 1) (u := u) (V := q * p) (R := 1)
      Nat.prime_two (fun h => (Nat.not_even_iff_odd.2 (Odd.mul (hq.odd_of_ne_two hq2)
        (hp.odd_of_ne_two hp2))) (even_iff_two_dvd.2 h)) (by norm_num) (Nat.coprime_one_right _)
      hV hlu hcu hs7 hpos
    exact ⟨m, hm, by rw [show 2 * q * p = 2 ^ 1 * (q * p) * 1 by ring]; exact hd⟩


/-- **A248008 for `n = 2W`**, `W` odd with `gcd(W, σ W) = 1`, `4 ∣ σ W`, `7 ∤ W`:
the witness is `m = 7 σ(W) - 2W`. -/
theorem a248008_two_mul_odd {W : ℕ} (hW : Odd W) (hcop : Nat.Coprime W (sigma 1 W))
    (h4 : 4 ∣ sigma 1 W) (h7 : ¬ 7 ∣ W) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * W ∣ sigma 1 (m * (2 * W)) := by
  obtain ⟨t, ht⟩ := h4
  obtain ⟨w, hw⟩ := hW
  have hW0 : 0 < W := by omega
  have hSW : W ≤ sigma 1 W := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self W hW0.ne')
  set u := 2 * t + 2 * w + 1 with hu
  have hcu : sigma 1 W + (2 - 1) * (2 ^ 1 * W * 1) = 2 ^ 1 * u := by rw [ht, hu, hw]; ring
  have hlu : ¬ 2 ∣ u := by rw [hu]; omega
  have hs7 : sigma 1 (2 ^ (1 + 1)) = 7 := by decide
  have hsV : Nat.Coprime (sigma 1 (2 ^ (1 + 1))) W := by
    rw [hs7]; exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7
  have hpos : 2 ^ 1 * W * 1 < sigma 1 (2 ^ (1 + 1)) * sigma 1 W := by rw [hs7]; omega
  obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := 2) (a := 1) (c := 1) (u := u) (V := W) (R := 1)
    Nat.prime_two (by rw [hw]; omega) (by norm_num) (Nat.coprime_one_right _) hcop hlu hcu hsV hpos
  exact ⟨m, hm, by simpa using hd⟩

lemma sig_mul_prime {M p : ℕ} (hp : p.Prime) (h : ¬ p ∣ M) : sigma 1 (M * p) = sigma 1 M * (p + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.Coprime.symm ((hp.coprime_iff_not_dvd).2 h))),
    sigma_one_apply p, hp.sum_divisors]


/-- **A248008 for `n = 15p`** with `p ≥ 1650` prime. -/
theorem a248008_fifteen_large {p : ℕ} (hp : p.Prime) (hbig : 1650 ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m + 15 * p ∣ sigma 1 (m * (15 * p)) := by
  have hsp : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have h5p : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).2 (by omega)
  by_cases hdiv : 5 ∣ p + 1
  · obtain ⟨c, u, hlu, hcu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := sigma 1 p + (5 - 1) * (5 ^ 1 * p * 3)) (by rw [hsp]; omega) 5 (by norm_num)
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; exfalso; apply hlu
        rw [pow_zero, one_mul] at hcu; rw [← hcu, hsp]
        exact dvd_add hdiv ⟨4 * p * 3, by ring⟩
      · exact h
    obtain ⟨m, hm, hd⟩ := a248008_large_prime (l := 5) (a := 1) (R := 3) (by norm_num) hp
      (by omega) (by decide) (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
      (by norm_num) hlu hcu (le_trans (by norm_num) (Nat.le_self_pow (by omega) 5))
      (by norm_num; omega)
    exact ⟨m, hm, by rw [show 15 * p = 5 ^ 1 * p * 3 by ring]; exact hd⟩
  · have hsV : sigma 1 (5 * p) = 6 * (p + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime h5p, hsp, show sigma 1 5 = 6 by decide]
    have hV : Nat.Coprime (5 * p) (sigma 1 (5 * p)) := by
      rw [hsV]
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_right (by decide)
        exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hdiv
      · apply Nat.Coprime.mul_right
        · exact (hp.coprime_iff_not_dvd).2 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
        · exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
    have hcu : sigma 1 (5 * p) + (3 - 1) * (3 ^ 1 * (5 * p) * 1) = 3 ^ 1 * (12 * p + 2) := by
      rw [hsV]; ring
    have h13 : sigma 1 (3 ^ (1 + 1)) = 13 := by decide
    have hs13 : Nat.Coprime (sigma 1 (3 ^ (1 + 1))) (5 * p) := by
      rw [h13]; apply Nat.Coprime.mul_right (by decide)
      exact (Nat.coprime_primes (by norm_num) hp).2 (by omega)
    obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := 3) (a := 1) (c := 1) (u := 12 * p + 2) (V := 5 * p) (R := 1)
      (by norm_num) (fun h => by
        rcases (Nat.Prime.dvd_mul (by norm_num)).1 h with h | h
        · norm_num at h
        · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h; omega)
      (by norm_num) (Nat.coprime_one_right _) hV (by omega) hcu hs13
      (by rw [h13, hsV]; nlinarith)
    exact ⟨m, hm, by rw [show 15 * p = 3 ^ 1 * (5 * p) * 1 by ring]; exact hd⟩



/-- **A248008 for `n = ℓ r p`**: `ℓ` an odd prime, `r` a prime with `ℓ^2 ∣ r + ℓ + 1` and
`gcd(ℓ^2 + ℓ + 1, r) = 1`, and `p` a prime with `p ≥ r^2 (r + r (r-1) ℓ + 1)` and
`p > ℓ^2 + ℓ + 1`. -/
theorem a248008_l_r_p {l r p : ℕ} (hl : l.Prime) (hr : r.Prime) (hp : p.Prime) (hl2 : l ≠ 2)
    (hlr : l ^ 2 ∣ r + l + 1) (h13 : Nat.Coprime (l ^ 2 + l + 1) r)
    (hbig : r * r * (r + (r * (r - 1) * l + 1)) ≤ p) (hbig2 : l ^ 2 + l + 1 < p) :
    ∃ m : ℕ, 0 < m ∧ m + l * r * p ∣ sigma 1 (m * (l * r * p)) := by
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hr2 : 2 ≤ r := hr.two_le
  have hrl : l + 1 < r := by
    obtain ⟨k, hk⟩ := hlr
    have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with h | h <;> [simp [h] at hk; exact h]
    nlinarith
  have hpr : r + 2 ≤ p := by
    have h3 : 3 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    have h4 : r * r ≤ r * r * (r + (r * (r - 1) * l + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsr : sigma 1 r = r + 1 := by rw [sigma_one_apply, hr.sum_divisors]
  have hsp : sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hcrp : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 (by omega)
  have hlp : l ≠ p := by nlinarith
  by_cases hdiv : r ∣ p + 1
  · obtain ⟨c, u, hlu, hcu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := sigma 1 p + (r - 1) * (r ^ 1 * p * l)) (by rw [hsp]; omega) r hr.ne_one
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; exfalso; apply hlu
        rw [pow_zero, one_mul] at hcu; rw [← hcu, hsp]
        exact dvd_add hdiv ⟨(r - 1) * p * l, by ring⟩
      · exact h
    obtain ⟨m, hm, hd⟩ := a248008_large_prime (l := r) (a := 1) (R := l) hr hp (by omega)
      (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hr hl).1 h; omega)
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      (by omega) hlu hcu (le_trans (by omega) (Nat.le_self_pow (by omega) r)) (by simpa using hbig)
    exact ⟨m, hm, by rw [show l * r * p = r ^ 1 * p * l by ring]; exact hd⟩
  · obtain ⟨k, hk⟩ := hlr
    -- r + 1 = l t with t ≡ -1 (mod l)
    have hsV : sigma 1 (r * p) = (r + 1) * (p + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcrp, hsr, hsp]
    have hV : Nat.Coprime (r * p) (sigma 1 (r * p)) := by
      rw [hsV]
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_right
        · exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right r)
        · exact (hr.coprime_iff_not_dvd).2 hdiv
      · apply Nat.Coprime.mul_right
        · exact (hp.coprime_iff_not_dvd).2 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
        · exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
    have hkl : 1 ≤ k * l := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hk
      · nlinarith
    have hrkZ : (r : ℤ) + 1 = l * (k * l - 1) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hk; push_cast at this; linear_combination this
    set u := (k * l - 1) * (p + 1) + (l - 1) * r * p with hu
    have hcu : sigma 1 (r * p) + (l - 1) * (l ^ 1 * (r * p) * 1) = l ^ 1 * u := by
      rw [hsV, hu]
      zify [hkl, show 1 ≤ l by omega]
      linear_combination (↑p + 1) * hrkZ
    have hlu : ¬ l ∣ u := by
      rintro ⟨w, hw⟩
      have hY : (u : ℤ) + 1 = l * (k * (p + 1) + r * p - p * (k * l - 1)) := by
        rw [hu]; push_cast [hkl, show 1 ≤ l by omega]
        linear_combination (-(p : ℤ)) * hrkZ
      have : (l : ℤ) ∣ 1 := ⟨k * (p + 1) + r * p - p * (k * l - 1) - w, by
        have hw' : (u : ℤ) = l * w := by exact_mod_cast hw
        linear_combination hY - hw'⟩
      have := Int.le_of_dvd (by norm_num) this
      omega
    have hs3 : sigma 1 (l ^ (1 + 1)) = l ^ 2 + l + 1 := by
      rw [sigma_one_apply_prime_pow hl]; simp [Finset.sum_range_succ]; ring
    have hsV3 : Nat.Coprime (sigma 1 (l ^ (1 + 1))) (r * p) := by
      rw [hs3]
      apply Nat.Coprime.mul_right h13
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h; have := Nat.le_of_dvd (by positivity) h; omega
    have hlrp : ¬ l ∣ r * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hl hr).1 h; omega
      · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 h)
    have hpos : l ^ 1 * (r * p) * 1 < sigma 1 (l ^ (1 + 1)) * sigma 1 (r * p) := by
      rw [hs3, hsV]; nlinarith
    obtain ⟨m, hm, hd⟩ := a248008_lemmaD (l := l) (a := 1) (c := 1) (u := u) (V := r * p) (R := 1)
      hl hlrp (by simpa using hl.ne_one) (Nat.coprime_one_right _) hV hlu hcu hsV3 hpos
    exact ⟨m, hm, by rw [show l * r * p = l ^ 1 * (r * p) * 1 by ring]; exact hd⟩


/-- Certificate lemma: if `A B` are coprime, `A B` is a unitary divisor of `m n`, and
`m + n ∣ σ A · σ B`, then `m + n ∣ σ (m n)`. -/
lemma cert_unitary {m n A B : ℕ} (hAB : Nat.Coprime A B) (hU : A * B ∣ m * n)
    (hc : Nat.Coprime (A * B) (m * n / (A * B))) (hd : m + n ∣ sigma 1 A * sigma 1 B) :
    m + n ∣ sigma 1 (m * n) := by
  have e : m * n = A * B * (m * n / (A * B)) := (Nat.mul_div_cancel' hU).symm
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc, isMultiplicative_sigma.map_mul_of_coprime hAB]
  exact hd.mul_right _


namespace A248008




lemma sigma_prime {P : ℕ} (hP : P.Prime) : sigma 1 P = P + 1 := by
  rw [sigma_one_apply, hP.sum_divisors]

/-- **Lifting lemma.** If `U` is coprime to `m₀ n₀` and `U (m₀ + n₀) ∣ σ(m₀ n₀)`, then
`m = U m₀` is a witness for `n = U n₀`. -/
theorem lift {U m₀ n₀ : ℕ} (hU : Nat.Coprime U (m₀ * n₀))
    (hd : U * (m₀ + n₀) ∣ sigma 1 (m₀ * n₀)) :
    U * m₀ + U * n₀ ∣ sigma 1 (U * m₀ * (U * n₀)) := by
  have e : U * m₀ * (U * n₀) = (U * U) * (m₀ * n₀) := by ring
  have hc : Nat.Coprime (U * U) (m₀ * n₀) := Nat.Coprime.mul_left hU hU
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc, ← mul_add]
  exact hd.mul_left _ |>.trans (by rw [mul_comm])

/-- **Goldbach-type construction.** If `n = t (P + Q + 1)` for distinct primes `P, Q` not
dividing `t n`, and `t ∣ σ(t n)`, then `m = t P Q` is a witness for `n`:
`m + n = t (P + 1) (Q + 1)` divides `σ(m n) = σ(t n) (P + 1) (Q + 1)`. -/
theorem goldbach {t n P Q : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hPQ : P ≠ Q)
    (hPn : ¬ P ∣ t * n) (hQn : ¬ Q ∣ t * n) (hn : n = t * (P + Q + 1))
    (ht : t ∣ sigma 1 (t * n)) :
    t * P * Q + n ∣ sigma 1 (t * P * Q * n) := by
  have hQP : ¬ Q ∣ t * n * P := by
    intro h
    rcases (Nat.Prime.dvd_mul hQ).1 h with h | h
    · exact hQn h
    · exact hPQ ((Nat.prime_dvd_prime_iff_eq hQ hP).1 h).symm
  have c1 : Nat.Coprime (t * n) P := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hP).2 hPn)
  have c2 : Nat.Coprime (t * n * P) Q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hQ).2 hQP)
  have e : t * P * Q * n = t * n * P * Q := by ring
  rw [e, isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sigma_prime hP, sigma_prime hQ]
  obtain ⟨k, hk⟩ := ht
  rw [hk]
  refine ⟨k, ?_⟩
  rw [hn]; ring

/-- **The `m = r n` family.** If `n ∣ σ(n²)`, then every prime `r ∤ n` gives a witness `m = r n`. -/
theorem prime_mul_self {n r : ℕ} (hr : r.Prime) (hrn : ¬ r ∣ n) (h : n ∣ sigma 1 (n * n)) :
    r * n + n ∣ sigma 1 (r * n * n) := by
  have hc : Nat.Coprime (n * n) r := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hr]
    intro h'; rcases (Nat.Prime.dvd_mul hr).1 h' with h' | h' <;> exact hrn h'
  have e : r * n * n = n * n * r := by ring
  rw [e, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime hr]
  obtain ⟨k, hk⟩ := h
  rw [hk]; exact ⟨k, by ring⟩


/-- Goldbach-type hypothesis **(GA)**: every even `N ≥ 22` is `P + Q` with distinct primes `P, Q`,
neither dividing `N + 1`. (It follows from Goldbach with more than `2ω(N+1)+1` representations; it fails at
`N = 6, 8, 14, 20` and has been checked for every even `22 ≤ N ≤ 2·10⁶`.) -/
def GA : Prop := ∀ N : ℕ, Even N → 22 ≤ N →
  ∃ P Q : ℕ, P.Prime ∧ Q.Prime ∧ P ≠ Q ∧ P + Q = N ∧ ¬ P ∣ N + 1 ∧ ¬ Q ∣ N + 1

lemma prime_ne_two_of_sum {P Q N : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hs : P + Q = N)
    (hN : Even N) (h20 : 20 ≤ N) : P ≠ 2 := by
  rintro rfl
  have hQe : Even Q := by
    obtain ⟨k, hk⟩ := hN; exact ⟨k - 1, by omega⟩
  have := hQ.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.1 hQe)
  omega

/-- **Conditional theorem.** Under (GA), A248008 holds for every `n = 2^a R` with `R` odd,
`R ≥ 23` and `2^a ∣ σ(R)`. In particular (`a = 0`) for every odd `n ≥ 23`. -/
theorem of_GA (hG : GA) {a R : ℕ} (hR : Odd R) (h21 : 23 ≤ R) (hdef : 2 ^ a ∣ sigma 1 R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hN : Even (R - 1) := by obtain ⟨k, hk⟩ := hR; exact ⟨k, by omega⟩
  obtain ⟨P, Q, hP, hQ, hPQ, hs, hPR, hQR⟩ := hG (R - 1) hN (by omega)
  have hR1 : R - 1 + 1 = R := by omega
  rw [hR1] at hPR hQR
  have hP2 : P ≠ 2 := prime_ne_two_of_sum hP hQ hs hN (by omega)
  have hQ2 : Q ≠ 2 := prime_ne_two_of_sum hQ hP (by omega) hN (by omega)
  have hcop : Nat.Coprime (2 ^ (a + a)) R :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by obtain ⟨k, hk⟩ := hR; omega))
  have notdvd : ∀ {X : ℕ}, X.Prime → X ≠ 2 → ¬ X ∣ R → ¬ X ∣ 2 ^ a * (2 ^ a * R) := by
    intro X hX hX2 hXR h
    have e : 2 ^ a * (2 ^ a * R) = 2 ^ (a + a) * R := by rw [pow_add]; ring
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hX).1 h with h | h
    · exact hX2 ((Nat.prime_dvd_prime_iff_eq hX Nat.prime_two).1 (hX.dvd_of_dvd_pow h))
    · exact hXR h
  have ht : 2 ^ a ∣ sigma 1 (2 ^ a * (2 ^ a * R)) := by
    have e : 2 ^ a * (2 ^ a * R) = 2 ^ (a + a) * R := by rw [pow_add]; ring
    rw [e, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact hdef.mul_left _
  have hn : 2 ^ a * R = 2 ^ a * (P + Q + 1) := by rw [hs]; congr 1; omega
  refine ⟨2 ^ a * P * Q, Nat.mul_pos (Nat.mul_pos (by positivity) hP.pos) hQ.pos, ?_⟩
  exact goldbach hP hQ hPQ (notdvd hP hP2 hPR) (notdvd hQ hQ2 hQR) hn ht




/-- **Deficient even case via Lemma D(2).** For `n = 2^a R` (`R` odd, `a ≥ 1`) with
`gcd(R, σ R) = 1`: write `σ R + 2^a R = 2^c u` with `u` odd. If `σ(2^(a+c)) = 2^(a+c+1) - 1`
is coprime to `R`, then `m = σ(2^(a+c)) σ(R) - n` is a witness. No hypothesis needed. -/
theorem a248008_deficient_D2 {a R c u : ℕ} (ha : 1 ≤ a) (hR : Odd R)
    (hcop : Nat.Coprime R (sigma 1 R)) (hcu : sigma 1 R + 2 ^ a * R = 2 ^ c * u) (hu : Odd u)
    (hM : Nat.Coprime (sigma 1 (2 ^ (a + c))) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have h2R : ¬ 2 ∣ R := by obtain ⟨k, hk⟩ := hR; omega
  have h2u : ¬ 2 ∣ u := by obtain ⟨k, hk⟩ := hu; omega
  have hR0 : 0 < R := by obtain ⟨k, hk⟩ := hR; omega
  have hT := sigma_prime_pow_mul_pred Nat.prime_two (a + c)
  have hpa : 2 ^ (a + 1) ≤ 2 ^ (a + c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hT' : 2 ^ a < sigma 1 (2 ^ (a + c)) := by
    rw [pow_succ] at hpa; simp at hT; omega
  have hsR : R ≤ sigma 1 R := sigma_ge_self hR0
  have hpos : 2 ^ a * R * 1 < sigma 1 (2 ^ (a + c)) * sigma 1 R := by
    rw [mul_one]
    calc 2 ^ a * R < sigma 1 (2 ^ (a + c)) * R := Nat.mul_lt_mul_of_pos_right hT' hR0
      _ ≤ sigma 1 (2 ^ (a + c)) * sigma 1 R := Nat.mul_le_mul_left _ hsR
  have := a248008_lemmaD (l := 2) (a := a) (c := c) (u := u) (V := R) (R := 1) Nat.prime_two h2R
    (by norm_num) (Nat.coprime_one_right _) hcop h2u (by simpa using hcu) hM hpos
  simpa using this

/-- **Per-`n` form used in the density-one theorem.** If `R` is odd, `2^a ∣ σ R`, and
`R - 1 = P + Q` with distinct primes `P, Q` (both odd) not dividing `R`, then `m = 2^a P Q`
is a witness for `n = 2^a R`. -/
theorem of_split {a R P Q : ℕ} (hR : Odd R) (hdef : 2 ^ a ∣ sigma 1 R) (hP : P.Prime) (hQ : Q.Prime)
    (hPQ : P ≠ Q) (hP2 : P ≠ 2) (hQ2 : Q ≠ 2) (hs : P + Q + 1 = R) (hPR : ¬ P ∣ R) (hQR : ¬ Q ∣ R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hcop : Nat.Coprime (2 ^ (a + a)) R :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by obtain ⟨k, hk⟩ := hR; omega))
  have e : 2 ^ a * (2 ^ a * R) = 2 ^ (a + a) * R := by rw [pow_add]; ring
  have notdvd : ∀ {X : ℕ}, X.Prime → X ≠ 2 → ¬ X ∣ R → ¬ X ∣ 2 ^ a * (2 ^ a * R) := by
    intro X hX hX2 hXR h
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hX).1 h with h | h
    · exact hX2 ((Nat.prime_dvd_prime_iff_eq hX Nat.prime_two).1 (hX.dvd_of_dvd_pow h))
    · exact hXR h
  have ht : 2 ^ a ∣ sigma 1 (2 ^ a * (2 ^ a * R)) := by
    rw [e, isMultiplicative_sigma.map_mul_of_coprime hcop]; exact hdef.mul_left _
  refine ⟨2 ^ a * P * Q, Nat.mul_pos (Nat.mul_pos (by positivity) hP.pos) hQ.pos, ?_⟩
  exact goldbach hP hQ hPQ (notdvd hP hP2 hPR) (notdvd hQ hQ2 hQR) (by rw [hs]) ht

end A248008




namespace A248008

lemma sig_prime' {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

lemma sig_two_pow (K : ℕ) : sigma 1 (2 ^ K) = 2 ^ (K + 1) - 1 := by
  have h := sigma_prime_pow_mul_pred Nat.prime_two K
  simpa using h

/-- Core option for `n = 2^a p`: Lemma D′ with `V = p`, `s ∣ p + 1`. -/
lemma two_pow_opt {a p s c w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : s ∣ p + 1)
    (hcu : s + 2 ^ a * p = 2 ^ c * w) (hw : Odd w) (hcop : ¬ p ∣ 2 ^ (a + c + 1) - 1)
    (hpos : 2 ^ a * p < (2 ^ (a + c + 1) - 1) * s) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  have h2p : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  have h2w : ¬ 2 ∣ w := by obtain ⟨k, hk⟩ := hw; omega
  have hsV : s ∣ sigma 1 p := by rw [sig_prime' hp]; exact hs
  have hcp : Nat.Coprime p (p + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
  have hV : Nat.Coprime p s := Nat.Coprime.coprime_dvd_right hs hcp
  have hT : Nat.Coprime (sigma 1 (2 ^ (a + c))) p := by
    rw [sig_two_pow]; exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hcop)
  have := a248008_lemmaD_div (l := 2) (a := a) (c := c) (u := w) (V := p) (R := 1) (s := s)
    Nat.prime_two h2p (by norm_num) (Nat.coprime_one_right _) hsV hV h2w (by simpa using hcu) hT
    (by rw [sig_two_pow]; simpa using hpos)
  simpa using this

lemma size_ok {a c i j u p : ℕ} (hpu : p + 1 = 2 ^ j * u) (hji : j ≤ c + i) :
    2 ^ a * p < (2 ^ (a + c + 1) - 1) * (2 ^ i * u) := by
  have h1 : 2 ^ (a + c) ≤ 2 ^ (a + c + 1) - 1 := by
    have := Nat.one_le_two_pow (n := a + c); rw [pow_succ]; omega
  have h2 : 2 ^ (a + j) ≤ 2 ^ (a + c) * 2 ^ i := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hpu; omega
    · exact h
  have ha0 : 0 < 2 ^ a := by positivity
  calc 2 ^ a * p < 2 ^ a * (p + 1) := Nat.mul_lt_mul_of_pos_left (by omega) ha0
    _ = 2 ^ (a + j) * u := by rw [hpu, pow_add]; ring
    _ ≤ (2 ^ (a + c) * 2 ^ i) * u := Nat.mul_le_mul_right _ h2
    _ ≤ (2 ^ (a + c + 1) - 1) * 2 ^ i * u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = (2 ^ (a + c + 1) - 1) * (2 ^ i * u) := by ring

/-- Option with `s = 2^i u`, `i < a` (then `c = i`). -/
lemma opt_low {a p i j u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hu : Odd u)
    (hpu : p + 1 = 2 ^ j * u) (hij : i ≤ j) (hia : i < a) (hji : j ≤ i + i)
    (hcop : ¬ p ∣ 2 ^ (a + i + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  have hs : 2 ^ i * u ∣ p + 1 := by
    rw [hpu]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hij) u
  have hcu : 2 ^ i * u + 2 ^ a * p = 2 ^ i * (u + 2 ^ (a - i) * p) := by
    have : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : Odd (u + 2 ^ (a - i) * p) := by
    have he : Even (2 ^ (a - i) * p) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact hu.add_even he
  exact two_pow_opt hp hp2 hs hcu hw hcop (size_ok hpu hji)

/-- Option with `s = p + 1 = 2^j u`, `j > a` (then `c = a`). -/
lemma opt_high {a p j u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpu : p + 1 = 2 ^ j * u) (hja : a < j) (hcop : ¬ p ∣ 2 ^ (a + a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hs : 2 ^ j * u ∣ p + 1 := by rw [hpu]
  have hcu : 2 ^ j * u + 2 ^ a * p = 2 ^ a * (2 ^ (j - a) * u + p) := by
    have : 2 ^ j = 2 ^ a * 2 ^ (j - a) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : Odd (2 ^ (j - a) * u + p) := by
    have he : Even (2 ^ (j - a) * u) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact he.add_odd hpo
  exact two_pow_opt hp hp2 hs hcu hw hcop (size_ok hpu (by omega))

lemma not_both {p E : ℕ} (hp : p.Prime) (h1 : p ∣ 2 ^ E - 1) (h2 : p ∣ 2 ^ (E + 1) - 1) : False := by
  have hE : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have e : 2 ^ (E + 1) - 1 = 2 * (2 ^ E - 1) + 1 := by rw [pow_succ]; omega
  rw [e] at h2
  have : p ∣ 1 := (Nat.dvd_add_right (h1.mul_left 2)).1 h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

lemma three_not_dvd (a : ℕ) : ¬ 3 ∣ 2 ^ (2 * a + 1) - 1 := by
  intro h
  have h4 : 4 ^ a % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have e : 2 ^ (2 * a + 1) = 2 * 4 ^ a := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e] at h
  omega

/-- **A248008 for every `n = 2^a p` with `a ≥ 4`**, except possibly when `p = 2^(2a+1) - 1`
(a Mersenne prime). Uniform proof: no case checking. -/
theorem two_pow_mul_prime_uniform {a p : ℕ} (ha : 4 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : p ≠ 2 ^ (2 * a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  obtain ⟨j, u, hu, hpu⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, pow_zero, one_mul] at hpu
      exfalso; obtain ⟨k, hk⟩ := hpo; obtain ⟨l, hl⟩ := hu; omega
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases lt_trichotomy j a with hja | hja | hja
  · -- j < a
    by_cases hj2 : 2 ≤ j
    · by_cases hc : p ∣ 2 ^ (a + j + 1) - 1
      · have hc' : ¬ p ∣ 2 ^ (a + (j - 1) + 1) - 1 := by
          intro h; have e : a + (j - 1) + 1 = a + j := by omega
          rw [e] at h; exact not_both hp h hc
        exact opt_low hp hp2 hu hpu (by omega) (by omega) (by omega) hc'
      · exact opt_low hp hp2 hu hpu le_rfl hja (by omega) hc
    · have hj : j = 1 := by omega
      subst hj
      by_cases hc : p ∣ 2 ^ (a + 1 + 1) - 1
      · have hc' : ¬ p ∣ 2 ^ (a + 0 + 1) - 1 := by
          intro h; exact not_both hp h (by simpa using hc)
        -- need p < 2^(a+1) - 1
        have hlt : p < 2 ^ (a + 1) - 1 := by
          by_contra hge
          push_neg at hge
          have hne : p ≠ 2 ^ (a + 1) - 1 := by
            intro h; apply hc'; rw [show a + 0 + 1 = a + 1 by omega, ← h]
          have hge' : 2 ^ (a + 1) ≤ p := by omega
          obtain ⟨k, hk⟩ := hc
          have hk1 : k = 1 := by
            have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by rw [pow_succ]; ring
            have hk0 : 1 ≤ k := by
              rcases Nat.eq_zero_or_pos k with h | h
              · rw [h, mul_zero] at hk; have := Nat.one_le_two_pow (n := a + 1); omega
              · exact h
            by_contra hk2
            have : 2 ≤ k := by omega
            have : 2 * p ≤ p * k := by nlinarith
            omega
          rw [hk1, mul_one] at hk
          have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by rw [pow_succ]; ring
          have hu2 : u = 2 ^ (a + 1) := by rw [pow_one] at hpu; omega
          obtain ⟨l, hl⟩ := hu
          have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
          omega
        have hs : 2 ^ 0 * u ∣ p + 1 := by rw [hpu]; simp
        have hcu : 2 ^ 0 * u + 2 ^ a * p = 2 ^ 0 * (u + 2 ^ a * p) := by ring
        have hw : Odd (u + 2 ^ a * p) := by
          have he : Even (2 ^ a * p) := by
            apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
          exact hu.add_even he
        have hpos : 2 ^ a * p < (2 ^ (a + 0 + 1) - 1) * (2 ^ 0 * u) := by
          rw [pow_one] at hpu
          have e : 2 ^ (a + 0 + 1) = 2 * 2 ^ a := by rw [add_zero, pow_succ]; ring
          rw [e, pow_zero, one_mul]
          have e2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
          rw [e2] at hlt
          have hX : 1 ≤ 2 ^ a := Nat.one_le_two_pow
          zify [hX, (by omega : 1 ≤ 2 * 2 ^ a)]
          push_cast
          have hp' : (p : ℤ) = 2 * u - 1 := by omega
          have hlt' : (u : ℤ) < 2 ^ a := by
            have : 2 * u < 2 * 2 ^ a := by omega
            exact_mod_cast (by omega : u < 2 ^ a)
          rw [hp']; nlinarith
        exact two_pow_opt hp hp2 hs hcu hw hc' hpos
      · exact opt_low hp hp2 hu hpu le_rfl (by omega) (by omega) hc
  · -- j = a : options i = a - 1 (E = 2a) and i = a - 2 (E = 2a - 1)
    subst hja
    by_cases hc : p ∣ 2 ^ (j + (j - 1) + 1) - 1
    · have hc' : ¬ p ∣ 2 ^ (j + (j - 2) + 1) - 1 := by
        intro h
        have e : j + (j - 1) + 1 = (j + (j - 2) + 1) + 1 := by omega
        rw [e] at hc; exact not_both hp h hc
      exact opt_low hp hp2 hu hpu (by omega) (by omega) (by omega) hc'
    · exact opt_low hp hp2 hu hpu (by omega) (by omega) (by omega) hc
  · -- j > a
    by_cases hc : p ∣ 2 ^ (a + a + 1) - 1
    · by_cases hj : j ≤ 2 * a - 2
      · have hc' : ¬ p ∣ 2 ^ (a + (a - 1) + 1) - 1 := by
          intro h
          have e : a + a + 1 = (a + (a - 1) + 1) + 1 := by omega
          rw [e] at hc; exact not_both hp h hc
        exact opt_low hp hp2 hu hpu (by omega) (by omega) (by omega) hc'
      · -- j ≥ 2a - 1 forces p = 2^(2a+1) - 1
        exfalso
        obtain ⟨k, hk⟩ := hc
        have e1 : a + a + 1 = 2 * a + 1 := by omega
        rw [e1] at hk
        have hbig : 2 ^ (2 * a + 1) ≤ 4 * (p + 1) := by
          have h1 : 2 ^ (2 * a - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hu1 : 1 ≤ u := by obtain ⟨l, hl⟩ := hu; omega
          have h2 : 2 ^ j ≤ p + 1 := by rw [hpu]; exact Nat.le_mul_of_pos_right _ hu1
          have e : 2 ^ (2 * a + 1) = 4 * 2 ^ (2 * a - 1) := by
            rw [show 2 * a + 1 = (2 * a - 1) + 2 by omega, pow_add]; ring
          omega
        have hX : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
        have hk4 : k ≤ 4 := by
          by_contra h5; push_neg at h5
          have : 5 * p ≤ p * k := by nlinarith
          have hp5 : 5 ≤ p := by
            by_contra h; push_neg at h
            have hp3' : p = 3 := by interval_cases p <;> simp_all (config := {decide := true})
            exact three_not_dvd a (by rw [hk, hp3']; exact dvd_mul_right 3 k)
          omega
        have hodd : Odd (p * k) := by
          rw [← hk]
          have : Even (2 ^ (2 * a + 1)) := (Nat.even_pow' (by omega)).2 even_two
          obtain ⟨r, hr⟩ := this
          exact ⟨r - 1, by omega⟩
        have hko : Odd k := (Nat.odd_mul.1 hodd).2
        interval_cases k
        · omega
        · exact hM (by omega)
        · obtain ⟨r, hr⟩ := hko; omega
        · exact three_not_dvd a ⟨p, by rw [hk]; ring⟩
        · obtain ⟨r, hr⟩ := hko; omega
    · exact opt_high hp hp2 hpu hja hc

end A248008


namespace A248008

/-- Witness `m = 2^a q` for `n = 2^a M` (`M`, `q` distinct odd primes). -/
lemma mers_witness {a M q : ℕ} (hM : M.Prime) (hq : q.Prime) (hMq : M ≠ q) (hM2 : M ≠ 2) (hq2 : q ≠ 2)
    (hd : 2 ^ a * q + 2 ^ a * M ∣ (2 ^ (a + a + 1) - 1) * (M + 1) * (q + 1)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * M ∣ sigma 1 (m * (2 ^ a * M)) := by
  refine ⟨2 ^ a * q, Nat.mul_pos (by positivity) hq.pos, ?_⟩
  have e : 2 ^ a * q * (2 ^ a * M) = 2 ^ (a + a) * M * q := by rw [pow_add]; ring
  have c1 : Nat.Coprime (2 ^ (a + a)) M :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hM).2 (Ne.symm hM2))
  have c2 : Nat.Coprime (2 ^ (a + a) * M) q := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
    · exact (Nat.coprime_primes hM hq).2 hMq
  rw [e, isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sig_two_pow, sig_prime' hM, sig_prime' hq]
  exact hd

theorem mersenne_17 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 8 * 131071 ∣ sigma 1 (m * (2 ^ 8 * 131071)) :=
  mers_witness (q := 8737) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem mersenne_19 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 9 * 524287 ∣ sigma 1 (m * (2 ^ 9 * 524287)) :=
  mers_witness (q := 74897) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

set_option maxRecDepth 200000 in
theorem mersenne_31 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 15 * 2147483647 ∣ sigma 1 (m * (2 ^ 15 * 2147483647)) :=
  mers_witness (q := 65537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end A248008


namespace A248008

lemma coprime_pow_sigma {p k : ℕ} (hp : p.Prime) : Nat.Coprime (p ^ k) (sigma 1 (p ^ k)) := by
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have e := sigma_prime_pow_mul_pred hp k
  have h1 : p ∣ p ^ (k + 1) - 1 := e ▸ h.mul_right _
  have h2 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have h3 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
  have : p ∣ 1 := by
    have := Nat.dvd_sub h2 h1
    rwa [show p ^ (k + 1) - (p ^ (k + 1) - 1) = 1 by omega] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

lemma two_pow_opt_V {a p k s c w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : s ∣ sigma 1 (p ^ k))
    (hcu : s + 2 ^ a * p ^ k = 2 ^ c * w) (hw : Odd w) (hcop : ¬ p ∣ 2 ^ (a + c + 1) - 1)
    (hpos : 2 ^ a * p ^ k < (2 ^ (a + c + 1) - 1) * s) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  have h2p : ¬ 2 ∣ p ^ k := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have h2w : ¬ 2 ∣ w := by obtain ⟨r, hr⟩ := hw; omega
  have hV : Nat.Coprime (p ^ k) s := Nat.Coprime.coprime_dvd_right hs (coprime_pow_sigma hp)
  have hT : Nat.Coprime (sigma 1 (2 ^ (a + c))) (p ^ k) := by
    rw [sig_two_pow]; exact Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hcop))
  have := a248008_lemmaD_div (l := 2) (a := a) (c := c) (u := w) (V := p ^ k) (R := 1) (s := s)
    Nat.prime_two h2p (by norm_num) (Nat.coprime_one_right _) hs hV h2w (by simpa using hcu) hT
    (by rw [sig_two_pow]; simpa using hpos)
  simpa using this

lemma size_ok_V {a c i j u V : ℕ} (hVu : V < 2 ^ j * u) (hji : j ≤ c + i) :
    2 ^ a * V < (2 ^ (a + c + 1) - 1) * (2 ^ i * u) := by
  have h1 : 2 ^ (a + c) ≤ 2 ^ (a + c + 1) - 1 := by
    have := Nat.one_le_two_pow (n := a + c); rw [pow_succ]; omega
  have h2 : 2 ^ (a + j) ≤ 2 ^ (a + c) * 2 ^ i := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha0 : 0 < 2 ^ a := by positivity
  calc 2 ^ a * V < 2 ^ a * (2 ^ j * u) := Nat.mul_lt_mul_of_pos_left hVu ha0
    _ = 2 ^ (a + j) * u := by rw [pow_add]; ring
    _ ≤ (2 ^ (a + c) * 2 ^ i) * u := Nat.mul_le_mul_right _ h2
    _ ≤ (2 ^ (a + c + 1) - 1) * 2 ^ i * u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = (2 ^ (a + c + 1) - 1) * (2 ^ i * u) := by ring

lemma opt_low_V {a p k i j u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hu : Odd u)
    (hSu : sigma 1 (p ^ k) = 2 ^ j * u) (hVu : p ^ k < 2 ^ j * u) (hij : i ≤ j) (hia : i < a)
    (hji : j ≤ i + i) (hcop : ¬ p ∣ 2 ^ (a + i + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  have hs : 2 ^ i * u ∣ sigma 1 (p ^ k) := by
    rw [hSu]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hij) u
  have hcu : 2 ^ i * u + 2 ^ a * p ^ k = 2 ^ i * (u + 2 ^ (a - i) * p ^ k) := by
    have : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : Odd (u + 2 ^ (a - i) * p ^ k) := by
    have he : Even (2 ^ (a - i) * p ^ k) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact hu.add_even he
  exact two_pow_opt_V hp hp2 hs hcu hw hcop (size_ok_V hVu hji)

lemma opt_high_V {a p k j u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hSu : sigma 1 (p ^ k) = 2 ^ j * u) (hVu : p ^ k < 2 ^ j * u) (hja : a < j)
    (hcop : ¬ p ∣ 2 ^ (a + a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  have hpo : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
  have hs : 2 ^ j * u ∣ sigma 1 (p ^ k) := by rw [hSu]
  have hcu : 2 ^ j * u + 2 ^ a * p ^ k = 2 ^ a * (2 ^ (j - a) * u + p ^ k) := by
    have : 2 ^ j = 2 ^ a * 2 ^ (j - a) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : Odd (2 ^ (j - a) * u + p ^ k) := by
    have he : Even (2 ^ (j - a) * u) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact he.add_odd hpo
  exact two_pow_opt_V hp hp2 hs hcu hw hcop (size_ok_V hVu (by omega))

/-- **A248008 for `n = 2^a p^k`** (`a ≥ 4`, `p` odd prime) whenever `4 ∣ σ(p^k)` (e.g. every
`k ≡ 3 mod 4`), except possibly when `p ∣ 2^(2a+1) - 1` and `2^(2a-1) ∣ σ(p^k)`. -/
theorem two_pow_mul_prime_pow {a p k : ℕ} (ha : 4 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (h4 : 4 ∣ sigma 1 (p ^ k))
    (hM : p ∣ 2 ^ (2 * a + 1) - 1 → ¬ 2 ^ (2 * a - 1) ∣ sigma 1 (p ^ k)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ k ∣ sigma 1 (m * (2 ^ a * p ^ k)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [pow_zero, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton] at h4; omega
    · exact h0
  have hlt : p ^ k < sigma 1 (p ^ k) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i := by
      calc 1 = p ^ 0 := by simp
        _ ≤ ∑ i ∈ Finset.range k, p ^ i :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk0)
    omega
  have hS0 : sigma 1 (p ^ k) ≠ 0 := by omega
  obtain ⟨j, u, hu, hSu⟩ := Nat.exists_eq_two_pow_mul_odd hS0
  have hVu : p ^ k < 2 ^ j * u := by rw [← hSu]; exact hlt
  have hj2 : 2 ≤ j := by
    by_contra hj; push_neg at hj
    rw [hSu] at h4
    obtain ⟨r, hr⟩ := hu
    interval_cases j <;> omega
  rcases lt_trichotomy j a with hja | hja | hja
  · by_cases hc : p ∣ 2 ^ (a + j + 1) - 1
    · have hc' : ¬ p ∣ 2 ^ (a + (j - 1) + 1) - 1 := by
        intro h; have e : a + (j - 1) + 1 = a + j := by omega
        rw [e] at h; exact not_both hp h hc
      exact opt_low_V hp hp2 hu hSu hVu (by omega) (by omega) (by omega) hc'
    · exact opt_low_V hp hp2 hu hSu hVu le_rfl hja (by omega) hc
  · subst hja
    by_cases hc : p ∣ 2 ^ (j + (j - 1) + 1) - 1
    · have hc' : ¬ p ∣ 2 ^ (j + (j - 2) + 1) - 1 := by
        intro h
        have e : j + (j - 1) + 1 = (j + (j - 2) + 1) + 1 := by omega
        rw [e] at hc; exact not_both hp h hc
      exact opt_low_V hp hp2 hu hSu hVu (by omega) (by omega) (by omega) hc'
    · exact opt_low_V hp hp2 hu hSu hVu (by omega) (by omega) (by omega) hc
  · by_cases hc : p ∣ 2 ^ (a + a + 1) - 1
    · by_cases hj : j ≤ 2 * a - 2
      · have hc' : ¬ p ∣ 2 ^ (a + (a - 1) + 1) - 1 := by
          intro h
          have e : a + a + 1 = (a + (a - 1) + 1) + 1 := by omega
          rw [e] at hc; exact not_both hp h hc
        exact opt_low_V hp hp2 hu hSu hVu (by omega) (by omega) (by omega) hc'
      · exfalso
        apply hM (by rw [show 2 * a + 1 = a + a + 1 by omega]; exact hc)
        rw [hSu]
        exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) u
    · exact opt_high_V hp hp2 hSu hVu hja hc

end A248008


namespace A248008

/-- **Mersenne-square family.** If `M = 2^(a+1) - 1` is prime, then `n = 2^a M²` has the
witness `m = 2^(a+1) M`: `m + n = 2^a M (M + 2)` and `σ(m n) = M (M + 2) · 2^(a+1) (1 + M²)`. -/
theorem mersenne_square {a M : ℕ} (hM : M.Prime) (hMa : M + 1 = 2 ^ (a + 1)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * M ^ 2 ∣ sigma 1 (m * (2 ^ a * M ^ 2)) := by
  have hM2 : M ≠ 2 := by
    intro h; rw [h] at hMa
    have : 2 ^ (a + 1) % 2 = 0 := by rw [pow_succ]; simp
    omega
  refine ⟨2 ^ (a + 1) * M, Nat.mul_pos (by positivity) hM.pos, ?_⟩
  have e : 2 ^ (a + 1) * M * (2 ^ a * M ^ 2) = 2 ^ (2 * a + 1) * M ^ 3 := by
    rw [show 2 * a + 1 = (a + 1) + a by omega, pow_add]; ring
  have c1 : Nat.Coprime (2 ^ (2 * a + 1)) (M ^ 3) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hM).2 (Ne.symm hM2))
  rw [e, isMultiplicative_sigma.map_mul_of_coprime c1, sig_two_pow, sigma_one_apply_prime_pow hM]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hY : 2 ^ (2 * a + 1 + 1) = (M + 1) * (M + 1) := by
    rw [show 2 * a + 1 + 1 = (a + 1) + (a + 1) by omega, pow_add, ← hMa]
  have hT : 2 ^ (2 * a + 1 + 1) - 1 = M * (M + 2) := by rw [hY]; ring_nf; omega
  have h2a : 2 * 2 ^ a = M + 1 := by rw [hMa, pow_succ]; ring
  rw [hT]
  refine ⟨2 * (1 + M ^ 2), ?_⟩
  have : 2 ^ (a + 1) * M + 2 ^ a * M ^ 2 = 2 ^ a * M * (M + 2) := by rw [pow_succ]; ring
  rw [this]
  -- σ(M^3) = 1 + M + M^2 + M^3 = (M+1)(1+M^2) = 2·2^a (1+M^2)
  have hs : 0 + M ^ 0 + M ^ 1 + M ^ 2 + M ^ 3 = 2 * 2 ^ a * (1 + M ^ 2) := by rw [h2a]; ring
  rw [hs]; ring

end A248008


namespace A248008

lemma sig_prime_cube {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 3) = (p + 1) * (p ^ 2 + 1) := by
  rw [sigma_one_apply_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- **The `D⁺` construction for `n = 2^a p²` when `p ∥ 2^(a+1) - 1`.** Write `2^(a+1) - 1 = p w`
with `p ∤ w`, `w ≠ 1`, and let `U` be the odd part of `σ(p³) = (p+1)(p²+1)`. Then
`m = (2^(a+1) - 1) U - 2^a p²` is a witness (`p ∥ m`, `m` odd, `m + n ∣ σ(2^a) σ(p³)`). -/
theorem two_pow_mul_prime_sq_Dplus {a p w : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ (a + 1) - 1 = p * w) (hpw : ¬ p ∣ w) (hw1 : w ≠ 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ 2 ∣ sigma 1 (m * (2 ^ a * p ^ 2)) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have hTw : p * w + 1 = 2 * 2 ^ a := by omega
  have hw0 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, mul_zero] at hTw; have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
    · exact h
  obtain ⟨v, u, hu, hv⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  obtain ⟨r, hr⟩ := hpo
  set y := 2 * r ^ 2 + 2 * r + 1 with hy
  have hyo : Odd y := ⟨r ^ 2 + r, by rw [hy]; ring⟩
  have hp2y : p ^ 2 + 1 = 2 * y := by rw [hr, hy]; ring
  have hu1 : 1 ≤ u := by obtain ⟨k, hk⟩ := hu; omega
  -- positivity:  2^a p² < p w u y
  have hpos : 2 ^ a * p ^ 2 < p * w * (u * y) := by
    have key : (p * w + 1) * p ^ 2 < 2 * (p * w * (u * y)) := by
      rcases (show u = 1 ∨ 3 ≤ u by obtain ⟨k, hk⟩ := hu; omega) with h1 | h3
      · -- p + 1 = 2^v, so w ≡ 1 mod 2^v and w ≥ p + 2
        subst h1
        rw [mul_one] at hv
        have hvle : 2 ^ v ≤ 2 ^ (a + 1) := by
          have : p ≤ 2 ^ (a + 1) - 1 := by
            rw [hw]; exact Nat.le_mul_of_pos_right _ hw0
          omega
        have hva : v ≤ a + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).1 hvle
        have hsplit : 2 ^ (a + 1) = 2 ^ v * 2 ^ (a + 1 - v) := by rw [← pow_add]; congr 1; omega
        have e1 : 2 ^ v * w + 1 = 2 ^ v * 2 ^ (a + 1 - v) + w := by
          have : p * w + 1 = 2 ^ (a + 1) := by omega
          rw [hsplit] at this
          have hp' : p = 2 ^ v - 1 := by omega
          rw [hp'] at this
          have h1v : 1 ≤ 2 ^ v := Nat.one_le_two_pow
          have : (2 ^ v - 1) * w = 2 ^ v * w - w := by rw [Nat.sub_mul, one_mul]
          have hle : w ≤ 2 ^ v * w := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hd : 2 ^ v ∣ w - 1 := by
          have h3 : w - 1 = 2 ^ v * w - 2 ^ v * 2 ^ (a + 1 - v) := by omega
          rw [h3]; exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
        have hw2 : 2 ^ v ≤ w - 1 := Nat.le_of_dvd (by omega) hd
        have hwp : p + 2 ≤ w := by omega
        nlinarith
      · have hA : p ^ 2 ≤ p * w * p ^ 2 := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hw0)
        have hB : 0 < p * w := Nat.mul_pos (by omega) hw0
        calc (p * w + 1) * p ^ 2 < p * w * 3 * (p ^ 2 + 1) := by nlinarith
          _ ≤ p * w * u * (p ^ 2 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
          _ = 2 * (p * w * (u * y)) := by rw [hp2y]; ring
    have : 2 * (2 ^ a * p ^ 2) = (p * w + 1) * p ^ 2 := by rw [hTw]; ring
    omega
  set m := p * w * (u * y) - 2 ^ a * p ^ 2 with hm
  have hm0 : 0 < m := by omega
  -- p ∣ m with cofactor m₁
  set m₁ := w * (u * y) - 2 ^ a * p with hm₁
  have hmm : m = p * m₁ := by
    rw [hm, hm₁, Nat.mul_sub]; ring_nf
  have hpU : ¬ p ∣ u * y := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have : p ∣ p + 1 := by rw [hv]; exact Dvd.dvd.mul_left h _
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · have : p ∣ p ^ 2 + 1 := by rw [hp2y]; exact Dvd.dvd.mul_left h _
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_pow_self p (by norm_num))).1 this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hpm₁ : ¬ p ∣ m₁ := by
    intro h
    have h2 : p ∣ 2 ^ a * p := dvd_mul_left _ _
    have hle : 2 ^ a * p ≤ w * (u * y) := by
      have : 0 < m₁ := by
        rcases Nat.eq_zero_or_pos m₁ with h0 | h0
        · rw [h0, mul_zero] at hmm; omega
        · exact h0
      omega
    have : p ∣ w * (u * y) := by
      have := Nat.dvd_add h h2
      rwa [hm₁, Nat.sub_add_cancel hle] at this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact hpw h
    · exact hpU h
  have hm₁o : Odd m₁ := by
    have hmo : Odd m := by
      have hTo : Odd (p * w * (u * y)) := by
        have : Odd (p * w) := by
          rw [← hw]; exact Nat.Even.sub_odd hX ((Nat.even_pow' (by omega)).2 even_two) odd_one
        exact this.mul (hu.mul hyo)
      have hne : Even (2 ^ a * p ^ 2) := by
        apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
      rw [hm]; exact Nat.Odd.sub_even (by omega) hTo hne
    rw [hmm] at hmo; exact (Nat.odd_mul.1 hmo).2
  refine ⟨m, hm0, ?_⟩
  apply cert_unitary (A := 2 ^ a) (B := p ^ 3)
  · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  · rw [hmm]; exact ⟨m₁, by ring⟩
  · have e : m * (2 ^ a * p ^ 2) / (2 ^ a * p ^ 3) = m₁ := by
      rw [hmm, show p * m₁ * (2 ^ a * p ^ 2) = (2 ^ a * p ^ 3) * m₁ by ring]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [e]
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
        (by obtain ⟨k, hk⟩ := hm₁o; omega))
    · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm₁)
  · rw [sig_two_pow, sig_prime_cube hp, hv, hp2y, hw]
    have : m + 2 ^ a * p ^ 2 = p * w * (u * y) := by omega
    rw [this]
    exact ⟨2 ^ v * 2, by ring⟩

end A248008


namespace A248008

/-- **A248008 for every `n = 2^a p²`** (`a ≥ 1`, `p` odd prime), except possibly when
`p² ∥ 2^(a+1) - 1`. Uniform: Lemma D(2), the `D⁺` construction, the Mersenne-square family, and a
merge at `p`. -/
theorem two_pow_mul_prime_sq {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (he2 : p ^ 2 ∣ 2 ^ (a + 1) - 1 → p ^ 3 ∣ 2 ^ (a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ 2 ∣ sigma 1 (m * (2 ^ a * p ^ 2)) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨r, hr⟩ := hpo; omega
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have h2le : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hsq : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  by_cases h1 : p ∣ 2 ^ (a + 1) - 1
  · by_cases h2 : p ^ 2 ∣ 2 ^ (a + 1) - 1
    · -- e ≥ 3: merge at p with V = 2^a, s = 2^(a+1) - 1, c = 2
      obtain ⟨w, hw⟩ := he2 h2
      have hpos2 : 0 < 2 ^ a := by positivity
      have hcu : (2 ^ (a + 1) - 1) + (p - 1) * (p ^ 2 * 2 ^ a * 1) = p ^ 2 * (p * w + (p - 1) * 2 ^ a) := by
        rw [hw]; ring
      have hu : ¬ p ∣ p * w + (p - 1) * 2 ^ a := by
        intro h
        have h' : p ∣ (p - 1) * 2 ^ a := (Nat.dvd_add_right (dvd_mul_right p w)).1 h
        rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
        · have : p ≤ p - 1 := Nat.le_of_dvd (by omega) h''; omega
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h''))
      have hσ4 : sigma 1 (p ^ (2 + 2)) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := by
        rw [sigma_one_apply_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
      have hodd4 : Nat.Coprime (sigma 1 (p ^ (2 + 2))) (2 ^ a) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, hσ4]
        have ho : Odd (1 + p + p ^ 2 + p ^ 3 + p ^ 4) :=
          (((odd_one.add_odd hpo).add_odd (hpo.pow (n := 2))).add_odd (hpo.pow (n := 3))).add_odd
            (hpo.pow (n := 4))
        intro h; obtain ⟨k, hk⟩ := ho; omega
      have hTodd : Nat.Coprime (2 ^ a) (2 ^ (a + 1) - 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h
        have : Even (2 ^ (a + 1)) := (Nat.even_pow' (by omega)).2 even_two
        obtain ⟨k, hk⟩ := this; omega
      have hge : p ^ 2 ≤ sigma 1 (p ^ (2 + 2)) := by
        have := sigma_ge_self (n := p ^ 4) (pow_pos hp.pos 4)
        have : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by norm_num)
        simp only [show 2 + 2 = 4 by norm_num]; omega
      have hpos : p ^ 2 * 2 ^ a * 1 < sigma 1 (p ^ (2 + 2)) * (2 ^ (a + 1) - 1) := by
        rw [mul_one]
        calc p ^ 2 * 2 ^ a < p ^ 2 * (2 ^ (a + 1) - 1) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos 2)
          _ ≤ sigma 1 (p ^ (2 + 2)) * (2 ^ (a + 1) - 1) := Nat.mul_le_mul_right _ hge
      have := a248008_lemmaD_div (l := p) (a := 2) (c := 2) (u := p * w + (p - 1) * 2 ^ a)
        (V := 2 ^ a) (R := 1) (s := 2 ^ (a + 1) - 1) hp
        (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)))
        (fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)) (Nat.coprime_one_right _)
        (by rw [sig_two_pow]) hTodd hu hcu hodd4 hpos
      obtain ⟨m, hm, hd⟩ := this
      exact ⟨m, hm, by rw [show 2 ^ a * p ^ 2 = p ^ 2 * 2 ^ a * 1 by ring]; exact hd⟩
    · -- e = 1
      obtain ⟨w, hw⟩ := h1
      have hpw : ¬ p ∣ w := by
        intro h; apply h2; obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hw, hk]; ring⟩
      by_cases hw1 : w = 1
      · subst hw1
        exact mersenne_square hp (by omega)
      · exact two_pow_mul_prime_sq_Dplus ha hp hp2 hw hpw hw1
  · -- e = 0: Lemma D(2) with V = p²
    have hs : sigma 1 (p ^ 2) ∣ sigma 1 (p ^ 2) := dvd_rfl
    have hwo : Odd (sigma 1 (p ^ 2) + 2 ^ a * p ^ 2) := by
      rw [hsq]
      have he : Even (2 ^ a * p ^ 2) := by
        apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
      have ho : Odd (p ^ 2 + p + 1) := by
        obtain ⟨r, hr⟩ := hpo; subst hr; exact ⟨2 * r ^ 2 + 3 * r + 1, by ring⟩
      exact ho.add_even he
    have hpos : 2 ^ a * p ^ 2 < (2 ^ (a + 0 + 1) - 1) * sigma 1 (p ^ 2) := by
      rw [hsq, add_zero, h2a]
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      have e : 2 * 2 ^ a - 1 = 2 ^ a + (2 ^ a - 1) := by omega
      rw [e]; nlinarith
    exact two_pow_opt_V (k := 2) (c := 0) hp hp2 hs (by simp) hwo (by simpa using h1) hpos

end A248008



set_option maxHeartbeats 0 in
theorem a248008_8_mul_prime {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 8 * p ∣ sigma 1 (m * (8 * p)) := by
  by_cases hbig : 128 < p
  · obtain ⟨m, hm, hd⟩ := a248008_two_pow_mul_prime (a := 3) (by norm_num) hp (by norm_num; exact hbig)
    rw [show 2 ^ 3 * p = 8 * p by ring] at hd
    exact ⟨m, hm, hd⟩
  · push Not at hbig
    interval_cases p <;> norm_num at hp
    · exact a248008_of_coprime_divisor (n := 8 * 2) (D := 31) (by norm_num) (by decide) (by decide)
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 3) (a := 1) (c := 1) (u := 17) (V := 8) (R := 1) (s := 3)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 17) (a := 0) (c := 1) (u := 38) (V := 5) (R := 8) (s := 6)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (5 : ℕ) = 1 * 5 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 3) (a := 0) (c := 2) (u := 13) (V := 8) (R := 7) (s := 5)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 19) (a := 0) (c := 1) (u := 84) (V := 11) (R := 8) (s := 12)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (11 : ℕ) = 1 * 11 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · exact a248008_of_coprime_divisor (n := 8 * 13) (D := 105) (by norm_num) (by decide)
        (by rw [sig_mul_prime (by norm_num) (by decide)]; decide)
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 59) (a := 0) (c := 1) (u := 134) (V := 17) (R := 8) (s := 18)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (17 : ℕ) = 1 * 17 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 11) (a := 0) (c := 1) (u := 140) (V := 19) (R := 8) (s := 20)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (19 : ℕ) = 1 * 19 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 43) (a := 0) (c := 1) (u := 180) (V := 23) (R := 8) (s := 12)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (23 : ℕ) = 1 * 23 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 31) (a := 0) (c := 1) (u := 225) (V := 29) (R := 8) (s := 15)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (29 : ℕ) = 1 * 29 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 29) (a := 0) (c := 1) (u := 240) (V := 31) (R := 8) (s := 16)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (31 : ℕ) = 1 * 31 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 43) (a := 0) (c := 1) (u := 290) (V := 37) (R := 8) (s := 38)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (37 : ℕ) = 1 * 37 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 11) (a := 0) (c := 1) (u := 302) (V := 41) (R := 8) (s := 42)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (41 : ℕ) = 1 * 41 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 23) (a := 0) (c := 1) (u := 330) (V := 43) (R := 8) (s := 22)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (43 : ℕ) = 1 * 43 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 41) (a := 0) (c := 1) (u := 368) (V := 47) (R := 8) (s := 48)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (47 : ℕ) = 1 * 47 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 29) (a := 0) (c := 1) (u := 410) (V := 53) (R := 8) (s := 18)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (53 : ℕ) = 1 * 53 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 17) (a := 0) (c := 1) (u := 446) (V := 59) (R := 8) (s := 30)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (59 : ℕ) = 1 * 59 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 71) (a := 0) (c := 1) (u := 482) (V := 61) (R := 8) (s := 62)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (61 : ℕ) = 1 * 61 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 13) (a := 0) (c := 1) (u := 500) (V := 67) (R := 8) (s := 68)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (67 : ℕ) = 1 * 67 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 19) (a := 0) (c := 1) (u := 540) (V := 71) (R := 8) (s := 36)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (71 : ℕ) = 1 * 71 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 17) (a := 0) (c := 1) (u := 554) (V := 73) (R := 8) (s := 74)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (73 : ℕ) = 1 * 73 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 23) (a := 0) (c := 1) (u := 608) (V := 79) (R := 8) (s := 80)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (79 : ℕ) = 1 * 79 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 29) (a := 0) (c := 1) (u := 644) (V := 83) (R := 8) (s := 84)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (83 : ℕ) = 1 * 83 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 23) (a := 0) (c := 1) (u := 683) (V := 89) (R := 8) (s := 45)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (89 : ℕ) = 1 * 89 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 113) (a := 0) (c := 1) (u := 770) (V := 97) (R := 8) (s := 98)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (97 : ℕ) = 1 * 97 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 43) (a := 0) (c := 1) (u := 790) (V := 101) (R := 8) (s := 34)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (101 : ℕ) = 1 * 101 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 5) (a := 0) (c := 2) (u := 136) (V := 103) (R := 8) (s := 104)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (103 : ℕ) = 1 * 103 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 11) (a := 0) (c := 1) (u := 788) (V := 107) (R := 8) (s := 108)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (107 : ℕ) = 1 * 107 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 19) (a := 0) (c := 1) (u := 829) (V := 109) (R := 8) (s := 55)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (109 : ℕ) = 1 * 109 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 59) (a := 0) (c := 1) (u := 889) (V := 113) (R := 8) (s := 19)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (113 : ℕ) = 1 * 113 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩
    · obtain ⟨m, hm, hd⟩ := a248008_lemmaD_div (l := 17) (a := 0) (c := 1) (u := 960) (V := 127) (R := 8) (s := 64)
        (by norm_num) (by decide) (by decide) (by decide) (by rw [show (127 : ℕ) = 1 * 127 by norm_num, sig_mul_prime (by norm_num) (by decide)]; decide) (by decide) (by decide)
        (by norm_num) (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide)
      exact ⟨m, hm, by norm_num at hd ⊢; exact hd⟩

namespace A248008

theorem mersenne_13 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 6 * 8191 ∣ sigma 1 (m * (2 ^ 6 * 8191)) :=
  mers_witness (q := 769) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- **A248008 for every `n = 2^a p`** (`a ≥ 1`, `p` prime), except possibly when
`p = 2^(2a+1) - 1` is a Mersenne prime with exponent `2a + 1 ≥ 61`. -/
theorem two_pow_mul_prime_all {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hM : p = 2 ^ (2 * a + 1) - 1 → a ∈ ({1, 2, 3, 6, 8, 9, 15} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- n = 2^(a+1)
    rw [show 2 ^ a * 2 = 2 ^ (a + 1) by ring]
    apply a248008_of_coprime_sigma
    · have : 2 ≤ 2 ^ (a + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [sig_two_pow]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      have : Even (2 ^ (a + 1 + 1)) := (Nat.even_pow' (by omega)).2 even_two
      have h1 : 1 ≤ 2 ^ (a + 1 + 1) := Nat.one_le_two_pow
      intro h; obtain ⟨k, hk⟩ := this; omega
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
  by_cases h4 : 4 ≤ a
  · by_cases hm : p = 2 ^ (2 * a + 1) - 1
    · have hmem := hM hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h <;> subst h <;> (try omega)
      · have : p = 8191 := by rw [hm]; norm_num
        subst this; exact mersenne_13
      · have : p = 131071 := by rw [hm]; norm_num
        subst this; exact mersenne_17
      · have : p = 524287 := by rw [hm]; norm_num
        subst this; exact mersenne_19
      · have : p = 2147483647 := by rw [hm]; norm_num
        subst this; exact mersenne_31
    · exact two_pow_mul_prime_uniform h4 hp hp2 hm
  · interval_cases a
    · simpa using a248008_two_mul_prime hp
    · have := a248008_four_mul_prime hp; rw [show (2:ℕ) ^ 2 = 4 by norm_num]; exact this
    · have := a248008_8_mul_prime hp; rw [show (2:ℕ) ^ 3 = 8 by norm_num]; exact this

end A248008


namespace A248008

lemma succ_dvd_sigma_odd_pow {p t : ℕ} (hp : p.Prime) : p + 1 ∣ sigma 1 (p ^ (2 * t + 1)) := by
  rw [sigma_one_apply_prime_pow hp]
  induction t with
  | zero => simp [Finset.sum_range_succ]; ring_nf; exact dvd_refl _
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 by ring, Finset.sum_range_add]
    apply dvd_add ih
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact ⟨p ^ (2 * t + 1 + 1), by ring⟩

/-- **A248008 for `n = 2^a p^k` with `k` odd** (`a ≥ 4`), except possibly when
`p ∣ 2^(2a+1) - 1` and `2^(2a-1) ∣ σ(p^k)`. -/
theorem two_pow_mul_prime_odd_pow {a p t : ℕ} (ha : 4 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : p ∣ 2 ^ (2 * a + 1) - 1 → ¬ 2 ^ (2 * a - 1) ∣ sigma 1 (p ^ (2 * t + 1))) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * t + 1) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * t + 1))) := by
  set k := 2 * t + 1 with hk
  have hsucc : p + 1 ∣ sigma 1 (p ^ k) := succ_dvd_sigma_odd_pow hp
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have h2σ : 2 ∣ sigma 1 (p ^ k) := (even_iff_two_dvd.1 (hpo.add_one)).trans hsucc
  by_cases h4 : 4 ∣ sigma 1 (p ^ k)
  · exact two_pow_mul_prime_pow ha hp hp2 h4 hM
  · -- σ(p^k) = 2 U with U odd
    obtain ⟨U, hU⟩ := h2σ
    have hUo : Odd U := by
      rcases Nat.even_or_odd U with ⟨r, hr⟩ | h
      · exfalso; apply h4; exact ⟨r, by rw [hU, hr]; ring⟩
      · exact h
    have hlt : p ^ k < sigma 1 (p ^ k) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i := by
        calc 1 = p ^ 0 := by simp
          _ ≤ ∑ i ∈ Finset.range k, p ^ i :=
            Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      omega
    have hSu : sigma 1 (p ^ k) = 2 ^ 1 * U := by rw [hU, pow_one]
    have hVu : p ^ k < 2 ^ 1 * U := by rw [← hSu]; exact hlt
    by_cases hc : p ∣ 2 ^ (a + 1 + 1) - 1
    · have hc' : ¬ p ∣ 2 ^ (a + 0 + 1) - 1 := by
        intro h; exact not_both hp h (by simpa using hc)
      -- option i = 0: s = U, needs 2^(a+1) (σ - p^k) > σ
      have hs : 2 ^ 0 * U ∣ sigma 1 (p ^ k) := by rw [hU]; simp
      have hcu : 2 ^ 0 * U + 2 ^ a * p ^ k = 2 ^ 0 * (U + 2 ^ a * p ^ k) := by ring
      have hw : Odd (U + 2 ^ a * p ^ k) := by
        have he : Even (2 ^ a * p ^ k) := by
          apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
        exact hUo.add_even he
      -- σ(p^k) = p σ(p^(k-1)) + 1 and σ(p^k) - p^k = σ(p^(k-1))
      have hrec : sigma 1 (p ^ k) = p * sigma 1 (p ^ (k - 1)) + 1 := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
          show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [pow_zero, show k - 1 + 1 - 1 = k - 1 by omega]
        rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
      have hdiff : sigma 1 (p ^ k) = p ^ k + sigma 1 (p ^ (k - 1)) := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
          show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
        simp only [show k - 1 + 1 = k by omega]; ring
      have hS1 : 1 ≤ sigma 1 (p ^ (k - 1)) := sigma_ge_self (pow_pos hp.pos _) |>.trans' (Nat.one_le_pow _ _ hp.pos)
      -- show p < 2^(a+1) - 1
      have hplt : p + 1 < 2 ^ (a + 1) := by
        by_contra hge; push_neg at hge
        have hne : p ≠ 2 ^ (a + 1) - 1 := by
          intro h; apply hc'; rw [show a + 0 + 1 = a + 1 by omega, ← h]
        have hge' : 2 ^ (a + 1) + 1 ≤ p := by
          have : 2 ^ (a + 1) ≤ p + 1 := hge
          have hpar : p ≠ 2 ^ (a + 1) := by
            intro h; rw [h] at hpo
            exact (Nat.not_even_iff_odd.2 hpo) ((Nat.even_pow' (by omega)).2 even_two)
          omega
        obtain ⟨kk, hkk⟩ := hc
        have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by rw [pow_succ]; ring
        have hk1 : kk = 1 := by
          have hk0 : 1 ≤ kk := by
            rcases Nat.eq_zero_or_pos kk with h | h
            · rw [h, mul_zero] at hkk; have := Nat.one_le_two_pow (n := a + 1 + 1); omega
            · exact h
          by_contra hk2
          have : 2 * p ≤ p * kk := by nlinarith [show 2 ≤ kk by omega]
          omega
        rw [hk1, mul_one] at hkk
        have hp1 : p + 1 = 2 ^ (a + 1 + 1) := by have := Nat.one_le_two_pow (n := a + 1 + 1); omega
        have : 2 ^ (a + 1 + 1) ∣ 2 * U := by rw [← hp1, ← hU]; exact hsucc
        have h4' : 4 ∣ 2 * U := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ a + 1 + 1)).trans this
        obtain ⟨r, hr⟩ := hUo; omega
      have hpos : 2 ^ a * p ^ k < (2 ^ (a + 0 + 1) - 1) * (2 ^ 0 * U) := by
        rw [add_zero, pow_zero, one_mul]
        have h2 : 2 * (2 ^ a * p ^ k) < (2 ^ (a + 1) - 1) * (2 * U) := by
          rw [← hU, hdiff]
          have e : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
          rw [e] at hplt ⊢
          have hX : 1 ≤ 2 ^ a := Nat.one_le_two_pow
          set S := sigma 1 (p ^ (k - 1))
          set V := p ^ k
          have hV : V = p * p ^ (k - 1) := by rw [hk]; simp [V]; rw [← pow_succ']
          have hVS : p ^ (k - 1) ≤ S := sigma_ge_self (pow_pos hp.pos _)
          -- (2X-1)(V+S) > 2XV  ⇔  2X S > V + S ; V = p p^(k-1) ≤ p S and p + 1 < 2X
          have hVle : V ≤ p * S := by rw [hV]; exact Nat.mul_le_mul_left _ hVS
          zify [(by omega : 1 ≤ 2 * 2 ^ a)]
          have hplt' : (p : ℤ) + 1 < 2 * 2 ^ a := by exact_mod_cast hplt
          have hVle' : (V : ℤ) ≤ p * S := by exact_mod_cast hVle
          have hS1' : (1 : ℤ) ≤ S := by exact_mod_cast hS1
          nlinarith
        have e3 : (2 ^ (a + 1) - 1) * (2 * U) = 2 * ((2 ^ (a + 1) - 1) * U) := by ring
        rw [e3] at h2; exact Nat.lt_of_mul_lt_mul_left h2
      exact two_pow_opt_V hp hp2 hs hcu hw hc' hpos
    · exact opt_low_V (i := 1) (j := 1) hp hp2 hUo hSu hVu le_rfl (by omega) (by omega) hc

end A248008


namespace A248008

lemma geom_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) : (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ n % 2 = 1 := Nat.odd_iff.1 hp.pow
    rw [this]; omega

lemma sigma_even_pow_odd {p h : ℕ} (hp : p.Prime) (hpo : Odd p) : Odd (sigma 1 (p ^ (2 * h))) := by
  rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, geom_mod_two hpo]; omega

lemma sigma_pow_gt {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p ^ (k + 1) + p ^ k < sigma 1 (p ^ (k + 1)) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
  have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i := by
    calc 1 = p ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range k, p ^ i :=
        Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  omega

/-- `D⁺` for `n = 2^a p^(2g)` (`g ≥ 1`) when `p ∥ 2^(a+1) - 1`, given `σ(p^(2g+1)) = 2^J U` with
`U` odd and `2^J ≤ p + 1`. -/
theorem two_pow_mul_prime_evenpow_Dplus {a p g w J U : ℕ} (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ (a + 1) - 1 = p * w) (hpw : ¬ p ∣ w)
    (hJU : sigma 1 (p ^ (2 * g + 1)) = 2 ^ J * U) (hU : Odd U) (hJ : 2 ^ J ≤ p + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * g) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * g))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨r, hr⟩ := hpo; omega
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have hTw : p * w + 1 = 2 * 2 ^ a := by omega
  have hw0 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, mul_zero] at hTw; have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
    · exact h
  set V := p ^ (2 * g) with hV
  have hVp : V = p * p ^ (2 * g - 1) := by rw [hV, ← pow_succ']; congr 1; omega
  have hσ : (p + 1) * V < 2 ^ J * U := by
    rw [← hJU]
    have := sigma_pow_gt (k := 2 * g) hp (by omega)
    have e2 : p ^ (2 * g + 1) + p ^ (2 * g) = (p + 1) * V := by rw [hV, pow_succ]; ring
    rw [e2] at this; exact this
  have hJ0 : 0 < 2 ^ J := by positivity
  -- positivity: V 2^a < p w U
  have hpos : 2 ^ a * V < p * w * U := by
    have h1 : 2 ^ J * ((p * w + 1) * V) ≤ 2 ^ J * (2 * (p * w) * V) := by
      apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; nlinarith
    have h2 : 2 * (p * w) * V * 2 ^ J ≤ 2 * (p * w) * ((p + 1) * V) := by
      have : V * 2 ^ J ≤ V * (p + 1) := Nat.mul_le_mul_left _ hJ
      nlinarith
    have h3 : 2 * (p * w) * ((p + 1) * V) < 2 * (p * w) * (2 ^ J * U) :=
      Nat.mul_lt_mul_of_pos_left hσ (by positivity)
    have h4 : 2 ^ J * ((p * w + 1) * V) < 2 ^ J * (2 * (p * w * U)) := by nlinarith
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    rw [hTw] at h5; nlinarith
  set m := p * w * U - 2 ^ a * V with hm
  have hm0 : 0 < m := by omega
  set m₁ := w * U - 2 ^ a * p ^ (2 * g - 1) with hm₁
  have hmm : m = p * m₁ := by rw [hm, hm₁, Nat.mul_sub, hVp]; ring_nf
  have hpU : ¬ p ∣ U := by
    intro h
    have h' : p ∣ sigma 1 (p ^ (2 * g + 1)) := by rw [hJU]; exact Dvd.dvd.mul_left h _
    have hc : Nat.Coprime p (sigma 1 (p ^ (2 * g + 1))) :=
      Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) (coprime_pow_sigma hp)
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h')
  have hpm₁ : ¬ p ∣ m₁ := by
    intro h
    have h2 : p ∣ 2 ^ a * p ^ (2 * g - 1) := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) _
    have hm₁0 : 0 < m₁ := by
      rcases Nat.eq_zero_or_pos m₁ with h0 | h0
      · rw [h0, mul_zero] at hmm; omega
      · exact h0
    have hle : 2 ^ a * p ^ (2 * g - 1) ≤ w * U := by omega
    have : p ∣ w * U := by
      have := Nat.dvd_add h h2
      rwa [hm₁, Nat.sub_add_cancel hle] at this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact hpw h
    · exact hpU h
  have hm₁o : Odd m₁ := by
    have hmo : Odd m := by
      have hTo : Odd (p * w * U) := by
        have : Odd (p * w) := by
          rw [← hw]; exact Nat.Even.sub_odd hX ((Nat.even_pow' (by omega)).2 even_two) odd_one
        exact this.mul hU
      have hne : Even (2 ^ a * V) := by
        apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
      rw [hm]; exact Nat.Odd.sub_even (by omega) hTo hne
    rw [hmm] at hmo; exact (Nat.odd_mul.1 hmo).2
  refine ⟨m, hm0, ?_⟩
  apply cert_unitary (A := 2 ^ a) (B := p ^ (2 * g + 1))
  · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  · rw [hmm, hV, pow_succ]; exact ⟨m₁, by ring⟩
  · have e : m * (2 ^ a * V) / (2 ^ a * p ^ (2 * g + 1)) = m₁ := by
      rw [hmm, hV, show p * m₁ * (2 ^ a * p ^ (2 * g)) = (2 ^ a * p ^ (2 * g + 1)) * m₁ by ring]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [e]
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
        (by obtain ⟨k, hk⟩ := hm₁o; omega))
    · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm₁)
  · rw [sig_two_pow, hJU, hw]
    have : m + 2 ^ a * V = p * w * U := by omega
    rw [this]
    exact ⟨2 ^ J, by ring⟩

end A248008


namespace A248008

lemma sigma_odd_pow_eq {p : ℕ} (g : ℕ) :
    ∑ i ∈ Finset.range (2 * g + 2), p ^ i = (p + 1) * ∑ j ∈ Finset.range (g + 1), p ^ (2 * j) := by
  induction g with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ g ih =>
    rw [show 2 * (g + 1) + 2 = (2 * g + 2) + 2 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (n := g + 1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring

lemma even_sq_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    (∑ j ∈ Finset.range n, p ^ (2 * j)) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (2 * n) % 2 = 1 := Nat.odd_iff.1 hp.pow
    rw [this]; omega

/-- Merge at `p` for `n = 2^a p^(2g)`: Lemma D′ with `V = 2^a`, `s ∣ 2^(a+1) - 1`. -/
lemma merge_p_opt {a p g c u s : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : s ∣ 2 ^ (a + 1) - 1) (hcu : s + (p - 1) * (p ^ (2 * g) * 2 ^ a * 1) = p ^ c * u)
    (hu : ¬ p ∣ u) (hev : Even (2 * g + c))
    (hpos : p ^ (2 * g) * 2 ^ a * 1 < sigma 1 (p ^ (2 * g + c)) * s) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * g) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * g))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hTo : Odd (2 ^ (a + 1) - 1) := Nat.Even.sub_odd hX ((Nat.even_pow' (by omega)).2 even_two) odd_one
  have hso : Odd s := Odd.of_dvd_nat hTo hs
  have hV : Nat.Coprime (2 ^ a) s := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (by obtain ⟨k, hk⟩ := hso; omega))
  have hsV : Nat.Coprime (sigma 1 (p ^ (2 * g + c))) (2 ^ a) := by
    obtain ⟨h, hh⟩ := hev
    have : 2 * g + c = 2 * h := by omega
    rw [this]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    obtain ⟨k, hk⟩ := sigma_even_pow_odd (h := h) hp hpo; omega
  have := a248008_lemmaD_div (l := p) (a := 2 * g) (c := c) (u := u) (V := 2 ^ a) (R := 1) (s := s) hp
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)))
    (fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)) (Nat.coprime_one_right _)
    (by rw [sig_two_pow]; exact hs) hV hu hcu hsV hpos
  obtain ⟨m, hm, hd⟩ := this
  exact ⟨m, hm, by rw [show 2 ^ a * p ^ (2 * g) = p ^ (2 * g) * 2 ^ a * 1 by ring]; exact hd⟩

/-- Option `s = p^i w` with `i < 2g` (then `c = i`). -/
lemma merge_p_low {a p g e w i : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hT : 2 ^ (a + 1) - 1 = p ^ e * w) (hpw : ¬ p ∣ w) (hie : i ≤ e) (hig : i < 2 * g)
    (hiev : Even i) (h2i : e ≤ 2 * i) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * g) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * g))) := by
  have hs : p ^ i * w ∣ 2 ^ (a + 1) - 1 := by rw [hT]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hie) w
  have hcu : p ^ i * w + (p - 1) * (p ^ (2 * g) * 2 ^ a * 1) =
      p ^ i * (w + (p - 1) * 2 ^ a * p ^ (2 * g - i)) := by
    have : p ^ (2 * g) = p ^ i * p ^ (2 * g - i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hu : ¬ p ∣ w + (p - 1) * 2 ^ a * p ^ (2 * g - i) := by
    intro h
    have : p ∣ (p - 1) * 2 ^ a * p ^ (2 * g - i) := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) _
    exact hpw ((Nat.dvd_add_left this).1 h)
  have hev : Even (2 * g + i) := (even_two_mul g).add hiev
  have hX : 2 ^ a < 2 ^ (a + 1) - 1 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rw [pow_succ]; omega
  have hpos : p ^ (2 * g) * 2 ^ a * 1 < sigma 1 (p ^ (2 * g + i)) * (p ^ i * w) := by
    rw [mul_one]
    have h1 : p ^ (2 * g + i) ≤ sigma 1 (p ^ (2 * g + i)) := sigma_ge_self (pow_pos hp.pos _)
    have h2 : p ^ e ≤ p ^ i * p ^ i := by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
    calc p ^ (2 * g) * 2 ^ a < p ^ (2 * g) * (p ^ e * w) := by
          rw [← hT]; exact Nat.mul_lt_mul_of_pos_left hX (pow_pos hp.pos _)
      _ ≤ p ^ (2 * g) * (p ^ i * p ^ i * w) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = p ^ (2 * g + i) * (p ^ i * w) := by rw [pow_add]; ring
      _ ≤ sigma 1 (p ^ (2 * g + i)) * (p ^ i * w) := Nat.mul_le_mul_right _ h1
  exact merge_p_opt ha hp hp2 hs hcu hu hev hpos

/-- Option `s = p^e w = 2^(a+1) - 1` with `e > 2g` (then `c = 2g`). -/
lemma merge_p_high {a p g e w : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hT : 2 ^ (a + 1) - 1 = p ^ e * w) (hge : 2 * g < e) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * g) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * g))) := by
  have hs : p ^ e * w ∣ 2 ^ (a + 1) - 1 := by rw [hT]
  have hcu : p ^ e * w + (p - 1) * (p ^ (2 * g) * 2 ^ a * 1) =
      p ^ (2 * g) * (p ^ (e - 2 * g) * w + (p - 1) * 2 ^ a) := by
    have : p ^ e = p ^ (2 * g) * p ^ (e - 2 * g) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hu : ¬ p ∣ p ^ (e - 2 * g) * w + (p - 1) * 2 ^ a := by
    intro h
    have h1 : p ∣ p ^ (e - 2 * g) * w := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    have h' : p ∣ (p - 1) * 2 ^ a := (Nat.dvd_add_right h1).1 h
    rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
    · have : p ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) h''
      have := hp.two_le; omega
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h''))
  have hev : Even (2 * g + 2 * g) := ⟨2 * g, rfl⟩
  have hX : 2 ^ a < 2 ^ (a + 1) - 1 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rw [pow_succ]; omega
  have hpos : p ^ (2 * g) * 2 ^ a * 1 < sigma 1 (p ^ (2 * g + 2 * g)) * (p ^ e * w) := by
    rw [mul_one, ← hT]
    have h1 : p ^ (2 * g) ≤ sigma 1 (p ^ (2 * g + 2 * g)) :=
      (Nat.pow_le_pow_right hp.pos (by omega)).trans (sigma_ge_self (pow_pos hp.pos _))
    calc p ^ (2 * g) * 2 ^ a < p ^ (2 * g) * (2 ^ (a + 1) - 1) :=
          Nat.mul_lt_mul_of_pos_left hX (pow_pos hp.pos _)
      _ ≤ sigma 1 (p ^ (2 * g + 2 * g)) * (2 ^ (a + 1) - 1) := Nat.mul_le_mul_right _ h1
  exact merge_p_opt ha hp hp2 hs hcu hu hev hpos

/-- e = 0 case: Lemma D(2) with `V = p^(2g)`. -/
lemma evenpow_D2 {a p g : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (h1 : ¬ p ∣ 2 ^ (a + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * g) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * g))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hso := sigma_even_pow_odd (h := g) hp hpo
  have hwo : Odd (sigma 1 (p ^ (2 * g)) + 2 ^ a * p ^ (2 * g)) := by
    have he : Even (2 ^ a * p ^ (2 * g)) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact hso.add_even he
  have hpos : 2 ^ a * p ^ (2 * g) < (2 ^ (a + 0 + 1) - 1) * sigma 1 (p ^ (2 * g)) := by
    rw [add_zero]
    have hX : 2 ^ a < 2 ^ (a + 1) - 1 := by
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      rw [pow_succ]; omega
    have h1' : p ^ (2 * g) ≤ sigma 1 (p ^ (2 * g)) := sigma_ge_self (pow_pos hp.pos _)
    calc 2 ^ a * p ^ (2 * g) < (2 ^ (a + 1) - 1) * p ^ (2 * g) :=
          Nat.mul_lt_mul_of_pos_right hX (pow_pos hp.pos _)
      _ ≤ (2 ^ (a + 1) - 1) * sigma 1 (p ^ (2 * g)) := Nat.mul_le_mul_left _ h1'
  exact two_pow_opt_V (k := 2 * g) (c := 0) hp hp2 dvd_rfl (by simp) hwo (by simpa using h1) hpos

/-- **A248008 for every `n = 2^a p^(4h)`** (`a, h ≥ 1`, `p` odd prime). Unconditional. -/
theorem two_pow_mul_prime_pow_four {a p h : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * (2 * h)) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * (2 * h)))) := by
  set g := 2 * h with hg
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hT0 : 2 ^ (a + 1) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨e, w, hpw, hT⟩ := Nat.exists_eq_pow_mul_and_not_dvd hT0 p hp.ne_one
  rcases Nat.lt_or_ge e 2 with he | he
  · interval_cases e
    · exact evenpow_D2 ha hp hp2 (by rw [hT, pow_zero, one_mul]; exact hpw)
    · -- e = 1: D⁺ with σ(p^(2g+1)) = (p+1) P2, P2 odd (g even)
      rw [pow_one] at hT
      obtain ⟨v, uu, huu, hv⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
      set P2 := ∑ j ∈ Finset.range (g + 1), p ^ (2 * j) with hP2
      have hP2o : Odd P2 := by
        rw [Nat.odd_iff, hP2, even_sq_sum_mod_two hpo]; omega
      have hJU : sigma 1 (p ^ (2 * g + 1)) = 2 ^ v * (uu * P2) := by
        rw [sigma_one_apply_prime_pow hp, show 2 * g + 1 + 1 = 2 * g + 2 by ring, sigma_odd_pow_eq, hv]
        ring
      have hJ : 2 ^ v ≤ p + 1 := by rw [hv]; exact Nat.le_mul_of_pos_right _ (by obtain ⟨k, hk⟩ := huu; omega)
      exact two_pow_mul_prime_evenpow_Dplus ha (by omega) hp hp2 hT hpw hJU (huu.mul hP2o) hJ
  · -- e ≥ 2
    rcases Nat.lt_or_ge (2 * g) e with hbig | hsmall
    · exact merge_p_high ha hp hp2 hT hbig
    · rcases Nat.even_or_odd e with hev | hod
      · by_cases heq : e = 2 * g
        · exact merge_p_low (i := 2 * g - 2) ha hp hp2 hT hpw (by omega) (by omega)
            ⟨g - 1, by omega⟩ (by omega)
        · exact merge_p_low (i := e) ha hp hp2 hT hpw le_rfl (by omega) hev (by omega)
      · exact merge_p_low (i := e - 1) ha hp hp2 hT hpw (by omega) (by obtain ⟨r, hr⟩ := hod; omega)
          (by obtain ⟨r, hr⟩ := hod; exact ⟨r, by omega⟩) (by omega)

end A248008


namespace A248008

/-- **A248008 for every `n = 2^a p^(2g)`** with `g ≥ 2`, except possibly when `p ∥ 2^(a+1) - 1`
and the 2-part of `σ(p^(2g+1))` exceeds `p + 1` (impossible for even `g`). -/
theorem two_pow_mul_prime_evenpow {a p g : ℕ} (ha : 1 ≤ a) (hg : 2 ≤ g) (hp : p.Prime) (hp2 : p ≠ 2)
    (hJ : ∀ w, 2 ^ (a + 1) - 1 = p * w → ¬ p ∣ w →
      ∃ J U, sigma 1 (p ^ (2 * g + 1)) = 2 ^ J * U ∧ Odd U ∧ 2 ^ J ≤ p + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * g) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * g))) := by
  have hX : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hT0 : 2 ^ (a + 1) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨e, w, hpw, hT⟩ := Nat.exists_eq_pow_mul_and_not_dvd hT0 p hp.ne_one
  rcases Nat.lt_or_ge e 2 with he | he
  · interval_cases e
    · exact evenpow_D2 ha hp hp2 (by rw [hT, pow_zero, one_mul]; exact hpw)
    · rw [pow_one] at hT
      obtain ⟨J, U, hJU, hU, hJ'⟩ := hJ w hT hpw
      exact two_pow_mul_prime_evenpow_Dplus ha (by omega) hp hp2 hT hpw hJU hU hJ'
  · rcases Nat.lt_or_ge (2 * g) e with hbig | hsmall
    · exact merge_p_high ha hp hp2 hT hbig
    · rcases Nat.even_or_odd e with hev | hod
      · by_cases heq : e = 2 * g
        · exact merge_p_low (i := 2 * g - 2) ha hp hp2 hT hpw (by omega) (by omega)
            ⟨g - 1, by omega⟩ (by omega)
        · exact merge_p_low (i := e) ha hp hp2 hT hpw le_rfl (by omega) hev (by omega)
      · exact merge_p_low (i := e - 1) ha hp hp2 hT hpw (by omega) (by obtain ⟨r, hr⟩ := hod; omega)
          (by obtain ⟨r, hr⟩ := hod; exact ⟨r, by omega⟩) (by omega)

end A248008


namespace A248008

/-- **Under GA, A248008 holds for every `n = 2^a p`.** The only cases not covered unconditionally
are Mersenne `p = 2^(2a+1) - 1`, and those are non-deficient (`σ(p) = 2^(2a+1)`). -/
theorem two_pow_mul_prime_of_GA (hG : GA) {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  by_cases hm : p = 2 ^ (2 * a + 1) - 1 ∧ a ∉ ({1, 2, 3, 6, 8, 9, 15} : Finset ℕ)
  · obtain ⟨hm, hna⟩ := hm
    have hX : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
    have hp1 : p + 1 = 2 ^ (2 * a + 1) := by omega
    have hpo : Odd p := by
      have h1 : 1 ≤ 2 ^ (2 * a) := Nat.one_le_two_pow
      have h2 : p + 1 = 2 * 2 ^ (2 * a) := by rw [hp1, pow_succ]; ring
      exact ⟨2 ^ (2 * a) - 1, by omega⟩
    have h23 : 23 ≤ p := by
      have h4 : 2 ≤ a := by
        by_contra h; push_neg at h; interval_cases a; simp at hna
      have : 2 ^ 5 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; omega
    have hdef : 2 ^ a ∣ sigma 1 p := by
      rw [sig_prime' hp, hp1]; exact Nat.pow_dvd_pow 2 (by omega)
    exact of_GA hG hpo h23 hdef
  · push_neg at hm
    exact two_pow_mul_prime_all ha hp hm

end A248008


namespace A248008

theorem odd_pow_deficient {a p t : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdefi : ¬ 2 ^ a ∣ sigma 1 (p ^ (2 * t + 1))) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * t + 1) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * t + 1))) := by
  set k := 2 * t + 1 with hk
  have hsucc : p + 1 ∣ sigma 1 (p ^ k) := succ_dvd_sigma_odd_pow hp
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have h2σ : 2 ∣ sigma 1 (p ^ k) := (even_iff_two_dvd.1 (hpo.add_one)).trans hsucc
  by_cases h4 : 4 ∣ sigma 1 (p ^ k)
  · have hS0 : sigma 1 (p ^ k) ≠ 0 := by
      have := sigma_ge_self (n := p ^ k) (pow_pos hp.pos _); have : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
      omega
    obtain ⟨j, u, hu, hSu⟩ := Nat.exists_eq_two_pow_mul_odd hS0
    have hlt : p ^ k < sigma 1 (p ^ k) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i := by
        calc 1 = p ^ 0 := by simp
          _ ≤ ∑ i ∈ Finset.range k, p ^ i :=
            Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      omega
    have hVu : p ^ k < 2 ^ j * u := by rw [← hSu]; exact hlt
    have hj2 : 2 ≤ j := by
      by_contra hj; push_neg at hj
      rw [hSu] at h4; obtain ⟨r, hr⟩ := hu
      interval_cases j <;> omega
    have hja : j < a := by
      by_contra hja; push_neg at hja
      apply hdefi; rw [hSu]; exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hja) u
    by_cases hc : p ∣ 2 ^ (a + j + 1) - 1
    · have hc' : ¬ p ∣ 2 ^ (a + (j - 1) + 1) - 1 := by
        intro h; have e : a + (j - 1) + 1 = a + j := by omega
        rw [e] at h; exact not_both hp h hc
      exact opt_low_V hp hp2 hu hSu hVu (by omega) (by omega) (by omega) hc'
    · exact opt_low_V hp hp2 hu hSu hVu le_rfl hja (by omega) hc
  · -- σ(p^k) = 2 U with U odd
    obtain ⟨U, hU⟩ := h2σ
    have hUo : Odd U := by
      rcases Nat.even_or_odd U with ⟨r, hr⟩ | h
      · exfalso; apply h4; exact ⟨r, by rw [hU, hr]; ring⟩
      · exact h
    have hlt : p ^ k < sigma 1 (p ^ k) := by
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i := by
        calc 1 = p ^ 0 := by simp
          _ ≤ ∑ i ∈ Finset.range k, p ^ i :=
            Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      omega
    have hSu : sigma 1 (p ^ k) = 2 ^ 1 * U := by rw [hU, pow_one]
    have hVu : p ^ k < 2 ^ 1 * U := by rw [← hSu]; exact hlt
    by_cases hc : p ∣ 2 ^ (a + 1 + 1) - 1
    · have hc' : ¬ p ∣ 2 ^ (a + 0 + 1) - 1 := by
        intro h; exact not_both hp h (by simpa using hc)
      -- option i = 0: s = U, needs 2^(a+1) (σ - p^k) > σ
      have hs : 2 ^ 0 * U ∣ sigma 1 (p ^ k) := by rw [hU]; simp
      have hcu : 2 ^ 0 * U + 2 ^ a * p ^ k = 2 ^ 0 * (U + 2 ^ a * p ^ k) := by ring
      have hw : Odd (U + 2 ^ a * p ^ k) := by
        have he : Even (2 ^ a * p ^ k) := by
          apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
        exact hUo.add_even he
      -- σ(p^k) = p σ(p^(k-1)) + 1 and σ(p^k) - p^k = σ(p^(k-1))
      have hrec : sigma 1 (p ^ k) = p * sigma 1 (p ^ (k - 1)) + 1 := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
          show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [pow_zero, show k - 1 + 1 - 1 = k - 1 by omega]
        rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
      have hdiff : sigma 1 (p ^ k) = p ^ k + sigma 1 (p ^ (k - 1)) := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
          show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
        simp only [show k - 1 + 1 = k by omega]; ring
      have hS1 : 1 ≤ sigma 1 (p ^ (k - 1)) := sigma_ge_self (pow_pos hp.pos _) |>.trans' (Nat.one_le_pow _ _ hp.pos)
      -- show p < 2^(a+1) - 1
      have hplt : p + 1 < 2 ^ (a + 1) := by
        by_contra hge; push_neg at hge
        have hne : p ≠ 2 ^ (a + 1) - 1 := by
          intro h; apply hc'; rw [show a + 0 + 1 = a + 1 by omega, ← h]
        have hge' : 2 ^ (a + 1) + 1 ≤ p := by
          have : 2 ^ (a + 1) ≤ p + 1 := hge
          have hpar : p ≠ 2 ^ (a + 1) := by
            intro h; rw [h] at hpo
            exact (Nat.not_even_iff_odd.2 hpo) ((Nat.even_pow' (by omega)).2 even_two)
          omega
        obtain ⟨kk, hkk⟩ := hc
        have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by rw [pow_succ]; ring
        have hk1 : kk = 1 := by
          have hk0 : 1 ≤ kk := by
            rcases Nat.eq_zero_or_pos kk with h | h
            · rw [h, mul_zero] at hkk; have := Nat.one_le_two_pow (n := a + 1 + 1); omega
            · exact h
          by_contra hk2
          have : 2 * p ≤ p * kk := by nlinarith [show 2 ≤ kk by omega]
          omega
        rw [hk1, mul_one] at hkk
        have hp1 : p + 1 = 2 ^ (a + 1 + 1) := by have := Nat.one_le_two_pow (n := a + 1 + 1); omega
        have : 2 ^ (a + 1 + 1) ∣ 2 * U := by rw [← hp1, ← hU]; exact hsucc
        have h4' : 4 ∣ 2 * U := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ a + 1 + 1)).trans this
        obtain ⟨r, hr⟩ := hUo; omega
      have hpos : 2 ^ a * p ^ k < (2 ^ (a + 0 + 1) - 1) * (2 ^ 0 * U) := by
        rw [add_zero, pow_zero, one_mul]
        have h2 : 2 * (2 ^ a * p ^ k) < (2 ^ (a + 1) - 1) * (2 * U) := by
          rw [← hU, hdiff]
          have e : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
          rw [e] at hplt ⊢
          have hX : 1 ≤ 2 ^ a := Nat.one_le_two_pow
          set S := sigma 1 (p ^ (k - 1))
          set V := p ^ k
          have hV : V = p * p ^ (k - 1) := by rw [hk]; simp [V]; rw [← pow_succ']
          have hVS : p ^ (k - 1) ≤ S := sigma_ge_self (pow_pos hp.pos _)
          -- (2X-1)(V+S) > 2XV  ⇔  2X S > V + S ; V = p p^(k-1) ≤ p S and p + 1 < 2X
          have hVle : V ≤ p * S := by rw [hV]; exact Nat.mul_le_mul_left _ hVS
          zify [(by omega : 1 ≤ 2 * 2 ^ a)]
          have hplt' : (p : ℤ) + 1 < 2 * 2 ^ a := by exact_mod_cast hplt
          have hVle' : (V : ℤ) ≤ p * S := by exact_mod_cast hVle
          have hS1' : (1 : ℤ) ≤ S := by exact_mod_cast hS1
          nlinarith
        have e3 : (2 ^ (a + 1) - 1) * (2 * U) = 2 * ((2 ^ (a + 1) - 1) * U) := by ring
        rw [e3] at h2; exact Nat.lt_of_mul_lt_mul_left h2
      exact two_pow_opt_V hp hp2 hs hcu hw hc' hpos
    · exact opt_low_V (i := 1) (j := 1) hp hp2 hUo hSu hVu le_rfl (by omega) (by omega) hc


/-- **Under GA, A248008 holds for every `n = 2^a p^k` with `k` odd.** Deficient cases are proved
unconditionally (`odd_pow_deficient`); non-deficient ones follow from GA (small `p^k` from the
`2^a p` theorem). -/
theorem odd_pow_of_GA (hG : GA) {a p t : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * t + 1) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * t + 1))) := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  by_cases hd : 2 ^ a ∣ sigma 1 (p ^ (2 * t + 1))
  · by_cases h23 : 23 ≤ p ^ (2 * t + 1)
    · exact of_GA hG hpo.pow h23 hd
    · push_neg at h23
      -- then t = 0 and p ≤ 19
      have ht : t = 0 := by
        by_contra ht
        have : p ^ 3 ≤ p ^ (2 * t + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        have : 27 ≤ p ^ 3 := by
          have : 3 ≤ p := by have := hp.two_le; obtain ⟨r, hr⟩ := hpo; omega
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ p ^ 3 := Nat.pow_le_pow_left this 3
        omega
      subst ht
      simp only [mul_zero, zero_add, pow_one] at h23 ⊢
      apply two_pow_mul_prime_all ha hp
      intro hm
      have h1 : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
      have : 2 ^ (2 * a + 1) ≤ 23 := by omega
      have ha1 : a = 1 := by
        by_contra h
        have : 2 ^ 5 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; omega
      subst ha1; decide
  · have ha2 : 2 ≤ a := by
      by_contra h; push_neg at h
      have ha1 : a = 1 := by omega
      subst ha1; apply hd
      rw [pow_one]
      have : p + 1 ∣ sigma 1 (p ^ (2 * t + 1)) := succ_dvd_sigma_odd_pow hp
      exact (even_iff_two_dvd.1 hpo.add_one).trans this
    exact odd_pow_deficient ha2 hp hp2 hd

end A248008


namespace A248008

lemma not_both2 {p E : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h1 : p ∣ 2 ^ E - 1) (h2 : p ∣ 2 ^ (E + 2) - 1) : False := by
  have hE : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have e : 2 ^ (E + 2) - 1 = 4 * (2 ^ E - 1) + 3 := by rw [pow_add]; omega
  rw [e] at h2
  have : p ∣ 3 := (Nat.dvd_add_right (h1.mul_left 4)).1 h2
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)

/-- General option for `n = 2^a R`, `R` odd with `gcd(R, σ R) = 1`, `σ R = 2^j u`:
take `s = 2^i u` with `i < a`, `j ≤ 2i`, and `2^(a+i+1) - 1` coprime to `R`. -/
lemma opt_low_R {a R i j u : ℕ} (hR : Odd R) (hRσ : Nat.Coprime R (sigma 1 R)) (hu : Odd u)
    (hSu : sigma 1 R = 2 ^ j * u) (hVu : R < 2 ^ j * u) (hij : i ≤ j) (hia : i < a)
    (hji : j ≤ i + i) (hcop : Nat.Coprime (2 ^ (a + i + 1) - 1) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hs : 2 ^ i * u ∣ sigma 1 R := by
    rw [hSu]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hij) u
  have hcu : 2 ^ i * u + 2 ^ a * R = 2 ^ i * (u + 2 ^ (a - i) * R) := by
    have : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : Odd (u + 2 ^ (a - i) * R) := by
    have he : Even (2 ^ (a - i) * R) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact hu.add_even he
  have h2R : ¬ 2 ∣ R := by obtain ⟨r, hr⟩ := hR; omega
  have h2w : ¬ 2 ∣ (u + 2 ^ (a - i) * R) := by obtain ⟨r, hr⟩ := hw; omega
  have hV : Nat.Coprime R (2 ^ i * u) := Nat.Coprime.coprime_dvd_right hs hRσ
  have hT : Nat.Coprime (sigma 1 (2 ^ (a + i))) R := by rw [sig_two_pow]; exact hcop
  have := a248008_lemmaD_div (l := 2) (a := a) (c := i) (u := u + 2 ^ (a - i) * R) (V := R) (R := 1)
    (s := 2 ^ i * u) Nat.prime_two h2R (by norm_num) (Nat.coprime_one_right _) hs hV h2w
    (by simpa using hcu) hT (by rw [sig_two_pow]; simpa using size_ok_V (a := a) hVu hji)
  simpa using this

/-- **Deficient `n = 2^a p^k q^l`** (`p, q` distinct primes `≥ 5`, `gcd(R, σ R) = 1` for
`R = p^k q^l`, and `4 ≤ v₂(σ R) < a`): A248008 holds. Three consecutive exponents are available,
and neither prime can kill two of them. -/
theorem two_pow_two_primes {a p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hRσ : Nat.Coprime (p ^ k * q ^ l) (sigma 1 (p ^ k * q ^ l)))
    (J u : ℕ) (hu : Odd u) (hSu : sigma 1 (p ^ k * q ^ l) = 2 ^ J * u) (hJ4 : 4 ≤ J) (hJa : J < a) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * (p ^ k * q ^ l) ∣ sigma 1 (m * (2 ^ a * (p ^ k * q ^ l))) := by
  set R := p ^ k * q ^ l with hRdef
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hR : Odd R := hpo.pow.mul hqo.pow
  have hVu : R < 2 ^ J * u := by
    rw [← hSu]
    have hR1 : 1 < R := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rcases Nat.eq_zero_or_pos l with hl | hl
        · exfalso; rw [hRdef, hk, hl] at hSu; simp at hSu
          have : 2 ^ 4 ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ4
          have : 1 ≤ u := by obtain ⟨r, hr⟩ := hu; omega
          nlinarith
        · have : q ≤ q ^ l := Nat.le_self_pow (by omega) q
          have : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
          rw [hRdef]; nlinarith
      · have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
        have : 1 ≤ q ^ l := Nat.one_le_pow _ _ hq.pos
        rw [hRdef]; nlinarith
    rw [sigma_one_apply, ← Finset.sum_erase_add _ _ (Nat.mem_divisors_self R (by omega))]
    have : 1 ≤ ∑ i ∈ R.divisors.erase R, i :=
      Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨by omega, Nat.one_mem_divisors.2 (by omega)⟩)
    omega
  -- a prime r ∣ 2^E - 1 with r ∣ R is p or q
  have key : ∀ E, ¬ Nat.Coprime (2 ^ E - 1) R → p ∣ 2 ^ E - 1 ∨ q ∣ 2 ^ E - 1 := by
    intro E h
    obtain ⟨r, hr, hr1, hr2⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
    rcases (Nat.Prime.dvd_mul hr).1 hr2 with h' | h'
    · left; rw [← (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h')]; exact hr1
    · right; rw [← (Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow h')]; exact hr1
  have bad : ∀ {r E F : ℕ}, r.Prime → 5 ≤ r → r ∣ 2 ^ E - 1 → r ∣ 2 ^ F - 1 → E < F → F ≤ E + 2 → False := by
    intro r E F hr hr5 h1 h2 hEF hFE
    rcases (show F = E + 1 ∨ F = E + 2 by omega) with rfl | rfl
    · exact not_both hr h1 h2
    · exact not_both2 hr (by omega) h1 h2
  set E0 := a + (J - 2) + 1
  by_cases c0 : Nat.Coprime (2 ^ (a + (J - 2) + 1) - 1) R
  · exact opt_low_R hR hRσ hu hSu hVu (by omega) (by omega) (by omega) c0
  by_cases c1 : Nat.Coprime (2 ^ (a + (J - 1) + 1) - 1) R
  · exact opt_low_R hR hRσ hu hSu hVu (by omega) (by omega) (by omega) c1
  by_cases c2 : Nat.Coprime (2 ^ (a + J + 1) - 1) R
  · exact opt_low_R hR hRσ hu hSu hVu (by omega) (by omega) (by omega) c2
  exfalso
  have e1 : a + (J - 1) + 1 = (a + (J - 2) + 1) + 1 := by omega
  have e2 : a + J + 1 = (a + (J - 2) + 1) + 2 := by omega
  rw [e1] at c1; rw [e2] at c2
  rcases key _ c0 with h0 | h0 <;> rcases key _ c1 with h1 | h1 <;> rcases key _ c2 with h2 | h2
  all_goals first
    | exact bad hp hp5 h0 h1 (by omega) (by omega)
    | exact bad hq hq5 h0 h1 (by omega) (by omega)
    | exact bad hp hp5 h0 h2 (by omega) (by omega)
    | exact bad hq hq5 h0 h2 (by omega) (by omega)
    | exact bad hp hp5 h1 h2 (by omega) (by omega)
    | exact bad hq hq5 h1 h2 (by omega) (by omega)

end A248008


namespace A248008

lemma dvd_pow_sub_of_two {p E F : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hEF : E < F)
    (h1 : p ∣ 2 ^ E - 1) (h2 : p ∣ 2 ^ F - 1) : p ∣ 2 ^ (F - E) - 1 := by
  have hE : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hD : 1 ≤ 2 ^ (F - E) := Nat.one_le_two_pow
  have e : 2 ^ F - 1 = 2 ^ E * (2 ^ (F - E) - 1) + (2 ^ E - 1) := by
    have : 2 ^ F = 2 ^ E * 2 ^ (F - E) := by rw [← pow_add]; congr 1; omega
    rw [this, Nat.mul_sub, mul_one]
    have : 2 ^ E ≤ 2 ^ E * 2 ^ (F - E) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [e] at h2
  have h3 : p ∣ 2 ^ E * (2 ^ (F - E) - 1) := (Nat.dvd_add_left h1).1 h2
  rcases (Nat.Prime.dvd_mul hp).1 h3 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)) hp2
  · exact h

/-- **Deficient `n = 2^a R` with many prime factors.** Let `R > 1` be odd with `gcd(R, σ R) = 1`,
`r = ω(R)`, `σ R = 2^J u` (`u` odd) with `2r ≤ J < a`, and suppose no prime factor of `R`
divides `2^j - 1` for `1 ≤ j ≤ r`. Then A248008 holds for `n = 2^a R`: among the `r + 1`
consecutive exponents available, each prime factor of `R` can block at most one. -/
theorem two_pow_many_primes {a R J u : ℕ} (hR : Odd R) (hR1 : 1 < R) (hRσ : Nat.Coprime R (sigma 1 R))
    (hu : Odd u) (hSu : sigma 1 R = 2 ^ J * u)
    (hJ : 2 * R.primeFactors.card ≤ J) (hJa : J < a)
    (hord : ∀ p ∈ R.primeFactors, ∀ j, 1 ≤ j → j ≤ R.primeFactors.card → ¬ p ∣ 2 ^ j - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  set r := R.primeFactors.card with hr
  have hR0 : R ≠ 0 := by omega
  have hVu : R < 2 ^ J * u := by
    rw [← hSu, sigma_one_apply, ← Finset.sum_erase_add _ _ (Nat.mem_divisors_self R hR0)]
    have : 1 ≤ ∑ i ∈ R.divisors.erase R, i :=
      Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨by omega, Nat.one_mem_divisors.2 hR0⟩)
    omega
  by_contra hno
  have blocked : ∀ j ∈ Finset.range (r + 1),
      ∃ p ∈ R.primeFactors, p ∣ 2 ^ (a + (J - r + j) + 1) - 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_contra hnp
    push_neg at hnp
    apply hno
    apply opt_low_R (i := J - r + j) (j := J) hR hRσ hu hSu hVu (by omega) (by omega) (by omega)
    by_contra hc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    exact hnp p (Nat.mem_primeFactors.2 ⟨hp, h2, hR0⟩) h1
  choose! f hf hfd using blocked
  have hmaps : Set.MapsTo f (Finset.range (r + 1) : Set ℕ) (R.primeFactors : Set ℕ) := by
    intro j hj; exact hf j hj
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  have hxr : x < r + 1 := Finset.mem_range.1 hx
  have hyr : y < r + 1 := Finset.mem_range.1 hy
  have hpx := hfd x hx
  have hpy := hfd y hy
  rw [hfxy] at hpx
  have hpf : f y ∈ R.primeFactors := hf y hy
  have hpP : (f y).Prime := (Nat.mem_primeFactors.1 hpf).1
  have hp2 : f y ≠ 2 := by
    intro h; have : 2 ∣ R := h ▸ (Nat.mem_primeFactors.1 hpf).2.1
    obtain ⟨k, hk⟩ := hR; omega
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · have := dvd_pow_sub_of_two hpP hp2 (by omega : a + (J - r + x) + 1 < a + (J - r + y) + 1) hpx hpy
    exact hord (f y) hpf (y - x) (by omega) (by omega)
      (by rwa [show a + (J - r + y) + 1 - (a + (J - r + x) + 1) = y - x by omega] at this)
  · have := dvd_pow_sub_of_two hpP hp2 (by omega : a + (J - r + y) + 1 < a + (J - r + x) + 1) hpy hpx
    exact hord (f y) hpf (x - y) (by omega) (by omega)
      (by rwa [show a + (J - r + x) + 1 - (a + (J - r + y) + 1) = x - y by omega] at this)

end A248008


namespace A248008

lemma opt_low_R' {a R i J u U1 : ℕ} (hR : Odd R) (hU1o : Odd U1) (hU1R : Nat.Coprime U1 R)
    (hSu : sigma 1 R = 2 ^ J * u) (hU1u : U1 ∣ u) (hiJ : i ≤ J) (hia : i < a)
    (hsize : R < 2 ^ (i + i) * U1) (hcop : Nat.Coprime (2 ^ (a + i + 1) - 1) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have hs : 2 ^ i * U1 ∣ sigma 1 R := by
    rw [hSu]; exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hiJ) hU1u
  have hcu : 2 ^ i * U1 + 2 ^ a * R = 2 ^ i * (U1 + 2 ^ (a - i) * R) := by
    have : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : Odd (U1 + 2 ^ (a - i) * R) := by
    have he : Even (2 ^ (a - i) * R) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    exact hU1o.add_even he
  have h2R : ¬ 2 ∣ R := by obtain ⟨r, hr⟩ := hR; omega
  have h2w : ¬ 2 ∣ (U1 + 2 ^ (a - i) * R) := by obtain ⟨r, hr⟩ := hw; omega
  have hV : Nat.Coprime R (2 ^ i * U1) := by
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2R))
    · exact hU1R.symm
  have hT : Nat.Coprime (sigma 1 (2 ^ (a + i))) R := by rw [sig_two_pow]; exact hcop
  have hpos : 2 ^ a * R * 1 < sigma 1 (2 ^ (a + i)) * (2 ^ i * U1) := by
    rw [sig_two_pow, mul_one]
    have h1 : 2 ^ (a + i) ≤ 2 ^ (a + i + 1) - 1 := by
      have := Nat.one_le_two_pow (n := a + i); rw [pow_succ]; omega
    calc 2 ^ a * R < 2 ^ a * (2 ^ (i + i) * U1) := Nat.mul_lt_mul_of_pos_left hsize (by positivity)
      _ = 2 ^ (a + i) * (2 ^ i * U1) := by rw [pow_add, pow_add]; ring
      _ ≤ (2 ^ (a + i + 1) - 1) * (2 ^ i * U1) := Nat.mul_le_mul_right _ h1
  have := a248008_lemmaD_div (l := 2) (a := a) (c := i) (u := U1 + 2 ^ (a - i) * R) (V := R) (R := 1)
    (s := 2 ^ i * U1) Nat.prime_two h2R (by norm_num) (Nat.coprime_one_right _) hs hV h2w
    (by simpa using hcu) hT hpos
  simpa using this

/-- **Deficient `n = 2^a R`, general form.** `R` odd, `r = ω(R)`, `σ R = 2^J u` with `r ≤ J < a`.
Let `U1 ∣ u` be odd and coprime to `R` with `R < 2^(2(J-r)) U1`, and suppose no prime factor of `R`
divides `2^j - 1` for `1 ≤ j ≤ r`. Then A248008 holds for `n = 2^a R`. -/
theorem two_pow_many_primes' {a R J u U1 : ℕ} (hR : Odd R) (hR0 : R ≠ 0)
    (hSu : sigma 1 R = 2 ^ J * u) (hU1o : Odd U1) (hU1R : Nat.Coprime U1 R) (hU1u : U1 ∣ u)
    (hrJ : R.primeFactors.card ≤ J) (hJa : J < a)
    (hsize : R < 2 ^ (2 * (J - R.primeFactors.card)) * U1)
    (hord : ∀ p ∈ R.primeFactors, ∀ j, 1 ≤ j → j ≤ R.primeFactors.card → ¬ p ∣ 2 ^ j - 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  set r := R.primeFactors.card with hr
  by_contra hno
  have blocked : ∀ j ∈ Finset.range (r + 1),
      ∃ p ∈ R.primeFactors, p ∣ 2 ^ (a + (J - r + j) + 1) - 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_contra hnp
    push_neg at hnp
    apply hno
    have hsz : R < 2 ^ ((J - r + j) + (J - r + j)) * U1 := by
      calc R < 2 ^ (2 * (J - r)) * U1 := hsize
        _ ≤ 2 ^ ((J - r + j) + (J - r + j)) * U1 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    apply opt_low_R' (i := J - r + j) (J := J) hR hU1o hU1R hSu hU1u (by omega) (by omega) hsz
    by_contra hc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    exact hnp p (Nat.mem_primeFactors.2 ⟨hp, h2, hR0⟩) h1
  choose! f hf hfd using blocked
  have hmaps : Set.MapsTo f (Finset.range (r + 1) : Set ℕ) (R.primeFactors : Set ℕ) := by
    intro j hj; exact hf j hj
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  have hxr : x < r + 1 := Finset.mem_range.1 hx
  have hyr : y < r + 1 := Finset.mem_range.1 hy
  have hpx := hfd x hx
  have hpy := hfd y hy
  rw [hfxy] at hpx
  have hpf : f y ∈ R.primeFactors := hf y hy
  have hpP : (f y).Prime := (Nat.mem_primeFactors.1 hpf).1
  have hp2 : f y ≠ 2 := by
    intro h; have : 2 ∣ R := h ▸ (Nat.mem_primeFactors.1 hpf).2.1
    obtain ⟨k, hk⟩ := hR; omega
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · have := dvd_pow_sub_of_two hpP hp2 (by omega : a + (J - r + x) + 1 < a + (J - r + y) + 1) hpx hpy
    exact hord (f y) hpf (y - x) (by omega) (by omega)
      (by rwa [show a + (J - r + y) + 1 - (a + (J - r + x) + 1) = y - x by omega] at this)
  · have := dvd_pow_sub_of_two hpP hp2 (by omega : a + (J - r + y) + 1 < a + (J - r + x) + 1) hpy hpx
    exact hord (f y) hpf (x - y) (by omega) (by omega)
      (by rwa [show a + (J - r + x) + 1 - (a + (J - r + y) + 1) = x - y by omega] at this)

end A248008


namespace A248008

/-- The `e = 2` case of `n = 2^a p²`: if `2^(a+1) - 1 = p² w` with `p ∤ w + (p - 1) 2^a`, merging at
`p` with `s = 2^(a+1) - 1` gives exponent `p⁴`. -/
theorem two_pow_mul_prime_sq_e2 {a p w : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hT : 2 ^ (a + 1) - 1 = p ^ 2 * w) (hu : ¬ p ∣ w + (p - 1) * 2 ^ a) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ^ (2 * 1) ∣ sigma 1 (m * (2 ^ a * p ^ (2 * 1))) := by
  have hs : p ^ 2 * w ∣ 2 ^ (a + 1) - 1 := by rw [hT]
  have hcu : p ^ 2 * w + (p - 1) * (p ^ (2 * 1) * 2 ^ a * 1) = p ^ 2 * (w + (p - 1) * 2 ^ a) := by ring
  have hev : Even (2 * 1 + 2) := ⟨2, rfl⟩
  have hX : 2 ^ a < 2 ^ (a + 1) - 1 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rw [pow_succ]; omega
  have hpos : p ^ (2 * 1) * 2 ^ a * 1 < sigma 1 (p ^ (2 * 1 + 2)) * (p ^ 2 * w) := by
    rw [mul_one, ← hT]
    have h1 : p ^ (2 * 1) ≤ sigma 1 (p ^ (2 * 1 + 2)) :=
      (Nat.pow_le_pow_right hp.pos (by omega)).trans (sigma_ge_self (pow_pos hp.pos _))
    calc p ^ (2 * 1) * 2 ^ a < p ^ (2 * 1) * (2 ^ (a + 1) - 1) :=
          Nat.mul_lt_mul_of_pos_left hX (pow_pos hp.pos _)
      _ ≤ sigma 1 (p ^ (2 * 1 + 2)) * (2 ^ (a + 1) - 1) := Nat.mul_le_mul_right _ h1
  exact merge_p_opt ha hp hp2 hs hcu hu hev hpos

end A248008


namespace A248008

lemma not_both_ell {l p K : ℕ} (hl : l.Prime) (hp : p.Prime) (hlp : l ≠ p)
    (h1 : p ∣ sigma 1 (l ^ K)) (h2 : p ∣ sigma 1 (l ^ (K + 1))) : False := by
  have e : sigma 1 (l ^ (K + 1)) = sigma 1 (l ^ K) + l ^ (K + 1) := by
    rw [sigma_one_apply_prime_pow hl, sigma_one_apply_prime_pow hl, Finset.sum_range_succ]
  rw [e] at h2
  have h3 : p ∣ l ^ (K + 1) := (Nat.dvd_add_right h1).1 h2
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h3)).symm

/-- **ℓ-deficient `n = ℓ^a p^k`** for any primes `ℓ ≠ p`: if `σ(p^k) = ℓ^J u` with `ℓ ∤ u` and
`2 ≤ J < a`, then A248008 holds. (For `ℓ = 2` this is the deficient case of `2^a p^k`.) -/
theorem ell_pow_mul_prime_pow {l p a k J u : ℕ} (hl : l.Prime) (hp : p.Prime) (hlp : l ≠ p)
    (hSu : sigma 1 (p ^ k) = l ^ J * u) (hlu : ¬ l ∣ u) (hJ2 : 2 ≤ J) (hJa : J < a) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * p ^ k ∣ sigma 1 (m * (l ^ a * p ^ k)) := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [pow_zero, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton] at hSu
      have : l ^ 2 ≤ l ^ J := Nat.pow_le_pow_right hl.pos hJ2
      have : 2 ≤ l := hl.two_le
      have hu0 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with h | h
        · rw [h, mul_zero] at hSu; omega
        · exact h
      nlinarith
    · exact h
  have hlt : p ^ k < l ^ J * u := by
    rw [← hSu, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i := by
      calc 1 = p ^ 0 := by simp
        _ ≤ ∑ i ∈ Finset.range k, p ^ i :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
    omega
  have hcopV : Nat.Coprime (p ^ k) (sigma 1 (p ^ k)) := coprime_pow_sigma hp
  have hlV : ¬ l ∣ p ^ k := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h))
  -- option with s = l^i u, i ∈ {J-1, J}
  have opt : ∀ i, i ≤ J → i < a → J ≤ i + i → ¬ p ∣ sigma 1 (l ^ (a + i)) →
      ∃ m : ℕ, 0 < m ∧ m + l ^ a * p ^ k ∣ sigma 1 (m * (l ^ a * p ^ k)) := by
    intro i hiJ hia hJi hcop
    have hs : l ^ i * u ∣ sigma 1 (p ^ k) := by
      rw [hSu]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow l hiJ) u
    have hcu : l ^ i * u + (l - 1) * (l ^ a * p ^ k * 1) = l ^ i * (u + (l - 1) * l ^ (a - i) * p ^ k) := by
      have : l ^ a = l ^ i * l ^ (a - i) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hw : ¬ l ∣ u + (l - 1) * l ^ (a - i) * p ^ k := by
      intro h
      have : l ∣ (l - 1) * l ^ (a - i) * p ^ k :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self l (by omega)) _) _
      exact hlu ((Nat.dvd_add_left this).1 h)
    have hV : Nat.Coprime (p ^ k) (l ^ i * u) := Nat.Coprime.coprime_dvd_right hs hcopV
    have hT : Nat.Coprime (sigma 1 (l ^ (a + i))) (p ^ k) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hcop))
    have hpos : l ^ a * p ^ k * 1 < sigma 1 (l ^ (a + i)) * (l ^ i * u) := by
      rw [mul_one]
      have h1 : l ^ (a + i) ≤ sigma 1 (l ^ (a + i)) := sigma_ge_self (pow_pos hl.pos _)
      have h2 : l ^ J ≤ l ^ i * l ^ i := by rw [← pow_add]; exact Nat.pow_le_pow_right hl.pos hJi
      calc l ^ a * p ^ k < l ^ a * (l ^ J * u) := Nat.mul_lt_mul_of_pos_left hlt (pow_pos hl.pos _)
        _ ≤ l ^ a * (l ^ i * l ^ i * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
        _ = l ^ (a + i) * (l ^ i * u) := by rw [pow_add]; ring
        _ ≤ sigma 1 (l ^ (a + i)) * (l ^ i * u) := Nat.mul_le_mul_right _ h1
    have := a248008_lemmaD_div (l := l) (a := a) (c := i) (u := u + (l - 1) * l ^ (a - i) * p ^ k)
      (V := p ^ k) (R := 1) (s := l ^ i * u) hl hlV (fun h => hl.one_lt.ne' (Nat.dvd_one.1 h))
      (Nat.coprime_one_right _) hs hV hw hcu hT hpos
    simpa using this
  by_cases hc : p ∣ sigma 1 (l ^ (a + J))
  · apply opt (J - 1) (by omega) (by omega) (by omega)
    intro h
    exact not_both_ell hl hp hlp h (by rw [show a + (J - 1) + 1 = a + J by omega]; exact hc)
  · exact opt J le_rfl hJa (by omega) hc

end A248008


namespace A248008

lemma sigma_pow_split {l : ℕ} (hl : l.Prime) {E F : ℕ} (hEF : E < F) :
    sigma 1 (l ^ F) = sigma 1 (l ^ E) + l ^ (E + 1) * sigma 1 (l ^ (F - E - 1)) := by
  rw [sigma_one_apply_prime_pow hl, sigma_one_apply_prime_pow hl, sigma_one_apply_prime_pow hl,
    show F + 1 = (E + 1) + (F - E - 1 + 1) by omega, Finset.sum_range_add, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [pow_add]

lemma dvd_sigma_diff {l p E F : ℕ} (hl : l.Prime) (hp : p.Prime) (hlp : l ≠ p) (hEF : E < F)
    (h1 : p ∣ sigma 1 (l ^ E)) (h2 : p ∣ sigma 1 (l ^ F)) : p ∣ sigma 1 (l ^ (F - E - 1)) := by
  rw [sigma_pow_split hl hEF] at h2
  have h3 : p ∣ l ^ (E + 1) * sigma 1 (l ^ (F - E - 1)) := (Nat.dvd_add_right h1).1 h2
  rcases (Nat.Prime.dvd_mul hp).1 h3 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm hlp
  · exact h

/-- **The general consecutive-exponent theorem.** Let `ℓ` be prime, `V > 1` with `ℓ ∤ V`,
`r = ω(V)`, `σ V = ℓ^J u`, and `U₁ ∣ u` with `ℓ ∤ U₁`, `gcd(U₁, V) = 1`, `V < ℓ^(2(J-r)) U₁`,
`r ≤ J < a`. If no prime factor of `V` divides `σ(ℓ^j)` for `j < r`, then A248008 holds for
`n = ℓ^a V`. -/
theorem ell_many_primes {l a V J u U1 : ℕ} (hl : l.Prime) (hlV : ¬ l ∣ V) (hV0 : V ≠ 0)
    (hSu : sigma 1 V = l ^ J * u) (hU1u : U1 ∣ u) (hlU1 : ¬ l ∣ U1) (hU1V : Nat.Coprime U1 V)
    (hrJ : V.primeFactors.card ≤ J) (hJa : J < a)
    (hsize : V < l ^ (2 * (J - V.primeFactors.card)) * U1)
    (hord : ∀ p ∈ V.primeFactors, ∀ j, j < V.primeFactors.card → ¬ p ∣ sigma 1 (l ^ j)) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * V ∣ sigma 1 (m * (l ^ a * V)) := by
  set r := V.primeFactors.card with hr
  have opt : ∀ i, i ≤ J → i < a → V < l ^ (i + i) * U1 → Nat.Coprime (sigma 1 (l ^ (a + i))) V →
      ∃ m : ℕ, 0 < m ∧ m + l ^ a * V ∣ sigma 1 (m * (l ^ a * V)) := by
    intro i hiJ hia hsz hT
    have hs : l ^ i * U1 ∣ sigma 1 V := by
      rw [hSu]; exact Nat.mul_dvd_mul (Nat.pow_dvd_pow l hiJ) hU1u
    have hcu : l ^ i * U1 + (l - 1) * (l ^ a * V * 1) = l ^ i * (U1 + (l - 1) * l ^ (a - i) * V) := by
      have : l ^ a = l ^ i * l ^ (a - i) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hw : ¬ l ∣ U1 + (l - 1) * l ^ (a - i) * V := by
      intro h
      have : l ∣ (l - 1) * l ^ (a - i) * V :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self l (by omega)) _) _
      exact hlU1 ((Nat.dvd_add_left this).1 h)
    have hVs : Nat.Coprime V (l ^ i * U1) := by
      apply Nat.Coprime.mul_right
      · exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hlV))
      · exact hU1V.symm
    have hpos : l ^ a * V * 1 < sigma 1 (l ^ (a + i)) * (l ^ i * U1) := by
      rw [mul_one]
      have h1 : l ^ (a + i) ≤ sigma 1 (l ^ (a + i)) := sigma_ge_self (pow_pos hl.pos _)
      calc l ^ a * V < l ^ a * (l ^ (i + i) * U1) := Nat.mul_lt_mul_of_pos_left hsz (pow_pos hl.pos _)
        _ = l ^ (a + i) * (l ^ i * U1) := by rw [pow_add, pow_add]; ring
        _ ≤ sigma 1 (l ^ (a + i)) * (l ^ i * U1) := Nat.mul_le_mul_right _ h1
    have := a248008_lemmaD_div (l := l) (a := a) (c := i) (u := U1 + (l - 1) * l ^ (a - i) * V)
      (V := V) (R := 1) (s := l ^ i * U1) hl hlV (fun h => hl.one_lt.ne' (Nat.dvd_one.1 h))
      (Nat.coprime_one_right _) hs hVs hw hcu hT hpos
    simpa using this
  by_contra hno
  have blocked : ∀ j ∈ Finset.range (r + 1), ∃ p ∈ V.primeFactors, p ∣ sigma 1 (l ^ (a + (J - r + j))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_contra hnp
    push_neg at hnp
    apply hno
    have hsz : V < l ^ ((J - r + j) + (J - r + j)) * U1 := by
      calc V < l ^ (2 * (J - r)) * U1 := hsize
        _ ≤ l ^ ((J - r + j) + (J - r + j)) * U1 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl.pos (by omega))
    apply opt (J - r + j) (by omega) (by omega) hsz
    by_contra hc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    exact hnp p (Nat.mem_primeFactors.2 ⟨hp, h2, hV0⟩) h1
  choose! f hf hfd using blocked
  have hmaps : Set.MapsTo f (Finset.range (r + 1) : Set ℕ) (V.primeFactors : Set ℕ) := by
    intro j hj; exact hf j hj
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  have hxr : x < r + 1 := Finset.mem_range.1 hx
  have hyr : y < r + 1 := Finset.mem_range.1 hy
  have hpx := hfd x hx
  have hpy := hfd y hy
  rw [hfxy] at hpx
  have hpf : f y ∈ V.primeFactors := hf y hy
  have hpP : (f y).Prime := (Nat.mem_primeFactors.1 hpf).1
  have hlp : l ≠ f y := by
    intro h; apply hlV; rw [h]; exact (Nat.mem_primeFactors.1 hpf).2.1
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · have := dvd_sigma_diff hl hpP hlp (by omega : a + (J - r + x) < a + (J - r + y)) hpx hpy
    exact hord (f y) hpf _ (by omega) this
  · have := dvd_sigma_diff hl hpP hlp (by omega : a + (J - r + y) < a + (J - r + x)) hpy hpx
    exact hord (f y) hpf _ (by omega) this

end A248008


namespace A248008

lemma win_aux1 {a r j : ℕ} (h : r ≤ a) (hj : j < r) : a + (a - r + j) = 2 * a - r + j := by omega
lemma win_aux2 {a r : ℕ} (h : r ≤ a) : a + a = 2 * a - r + r := by omega

/-- **The consecutive-exponent theorem above the deficiency line.** As `ell_many_primes`, but with
`a < J ≤ 2(a - r)`: the window of exponents `K ∈ [2a - r, 2a]` uses `s = ℓ^(K-a) U₁` for `K < 2a` and
`s = ℓ^J U₁` (which gives `K = 2a`). -/
theorem ell_many_primes_high {l a V J u U1 : ℕ} (hl : l.Prime) (hlV : ¬ l ∣ V) (hV0 : V ≠ 0)
    (hSu : sigma 1 V = l ^ J * u) (hU1u : U1 ∣ u) (hlU1 : ¬ l ∣ U1) (hU1V : Nat.Coprime U1 V)
    (hJa : a < J) (hJr : J ≤ 2 * (a - V.primeFactors.card)) (hra : V.primeFactors.card ≤ a)
    (hsize : V < l ^ (2 * (a - V.primeFactors.card)) * U1)
    (hord : ∀ p ∈ V.primeFactors, ∀ j, j < V.primeFactors.card → ¬ p ∣ sigma 1 (l ^ j)) :
    ∃ m : ℕ, 0 < m ∧ m + l ^ a * V ∣ sigma 1 (m * (l ^ a * V)) := by
  set r := V.primeFactors.card with hr
  clear_value r
  have hVs : ∀ i, Nat.Coprime V (l ^ i * U1) := by
    intro i
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hlV))
    · exact hU1V.symm
  -- generic Lemma D′ call
  have core : ∀ i c w, l ^ i * U1 ∣ sigma 1 V → l ^ i * U1 + (l - 1) * (l ^ a * V * 1) = l ^ c * w →
      ¬ l ∣ w → Nat.Coprime (sigma 1 (l ^ (a + c))) V → l ^ a * V * 1 < sigma 1 (l ^ (a + c)) * (l ^ i * U1) →
      ∃ m : ℕ, 0 < m ∧ m + l ^ a * V ∣ sigma 1 (m * (l ^ a * V)) := by
    intro i c w hs hcu hw hT hpos
    have := a248008_lemmaD_div (l := l) (a := a) (c := c) (u := w) (V := V) (R := 1) (s := l ^ i * U1)
      hl hlV (fun h => hl.one_lt.ne' (Nat.dvd_one.1 h)) (Nat.coprime_one_right _) hs (hVs i) hw hcu hT hpos
    simpa using this
  -- option for K = a + i with i < a
  have optlow : ∀ i, a - r ≤ i → i < a → Nat.Coprime (sigma 1 (l ^ (a + i))) V →
      ∃ m : ℕ, 0 < m ∧ m + l ^ a * V ∣ sigma 1 (m * (l ^ a * V)) := by
    intro i hi1 hi2 hT
    have hiJ : i ≤ J := by omega
    have hs : l ^ i * U1 ∣ sigma 1 V := by rw [hSu]; exact Nat.mul_dvd_mul (Nat.pow_dvd_pow l hiJ) hU1u
    have hcu : l ^ i * U1 + (l - 1) * (l ^ a * V * 1) = l ^ i * (U1 + (l - 1) * l ^ (a - i) * V) := by
      have : l ^ a = l ^ i * l ^ (a - i) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hw : ¬ l ∣ U1 + (l - 1) * l ^ (a - i) * V := by
      intro h
      have : l ∣ (l - 1) * l ^ (a - i) * V :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self l (by omega)) _) _
      exact hlU1 ((Nat.dvd_add_left this).1 h)
    have hpos : l ^ a * V * 1 < sigma 1 (l ^ (a + i)) * (l ^ i * U1) := by
      rw [mul_one]
      have h1 : l ^ (a + i) ≤ sigma 1 (l ^ (a + i)) := sigma_ge_self (pow_pos hl.pos _)
      have hsz : V < l ^ (i + i) * U1 :=
        lt_of_lt_of_le hsize (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl.pos (by omega)))
      calc l ^ a * V < l ^ a * (l ^ (i + i) * U1) := Nat.mul_lt_mul_of_pos_left hsz (pow_pos hl.pos _)
        _ = l ^ (a + i) * (l ^ i * U1) := by rw [pow_add, pow_add]; ring
        _ ≤ sigma 1 (l ^ (a + i)) * (l ^ i * U1) := Nat.mul_le_mul_right _ h1
    exact core i i _ hs hcu hw hT hpos
  -- option for K = 2a with i = J
  have opttop : Nat.Coprime (sigma 1 (l ^ (a + a))) V →
      ∃ m : ℕ, 0 < m ∧ m + l ^ a * V ∣ sigma 1 (m * (l ^ a * V)) := by
    intro hT
    have hs : l ^ J * U1 ∣ sigma 1 V := by rw [hSu]; exact Nat.mul_dvd_mul_left _ hU1u
    have hcu : l ^ J * U1 + (l - 1) * (l ^ a * V * 1) = l ^ a * (l ^ (J - a) * U1 + (l - 1) * V) := by
      have : l ^ J = l ^ a * l ^ (J - a) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hw : ¬ l ∣ l ^ (J - a) * U1 + (l - 1) * V := by
      intro h
      have h1 : l ∣ l ^ (J - a) * U1 := Dvd.dvd.mul_right (dvd_pow_self l (by omega)) _
      have h2 : l ∣ (l - 1) * V := (Nat.dvd_add_right h1).1 h
      rcases (Nat.Prime.dvd_mul hl).1 h2 with h3 | h3
      · have : l ≤ l - 1 := Nat.le_of_dvd (by have := hl.two_le; omega) h3
        have := hl.two_le; omega
      · exact hlV h3
    have hpos : l ^ a * V * 1 < sigma 1 (l ^ (a + a)) * (l ^ J * U1) := by
      rw [mul_one]
      have h1 : l ^ (a + a) ≤ sigma 1 (l ^ (a + a)) := sigma_ge_self (pow_pos hl.pos _)
      have hsz : V < l ^ (a + J) * U1 :=
        lt_of_lt_of_le hsize (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl.pos (by omega)))
      calc l ^ a * V < l ^ a * (l ^ (a + J) * U1) := Nat.mul_lt_mul_of_pos_left hsz (pow_pos hl.pos _)
        _ = l ^ (a + a) * (l ^ J * U1) := by rw [pow_add, pow_add]; ring
        _ ≤ sigma 1 (l ^ (a + a)) * (l ^ J * U1) := by
            apply Nat.mul_le_mul_right; exact h1.trans (le_of_eq rfl)
    exact core J a _ hs hcu hw hT hpos
  have key1 : ∀ j, j < r → a + (a - r + j) = 2 * a - r + j := fun j hj => win_aux1 hra hj
  have key2 : a + a = 2 * a - r + r := win_aux2 hra
  by_contra hno
  -- window K = 2a - r + j, j = 0..r
  have blocked : ∀ j ∈ Finset.range (r + 1), ∃ p ∈ V.primeFactors, p ∣ sigma 1 (l ^ (2 * a - r + j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_contra hnp
    push_neg at hnp
    apply hno
    have hcop : Nat.Coprime (sigma 1 (l ^ (2 * a - r + j))) V := by
      by_contra hc
      obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
      exact hnp p (Nat.mem_primeFactors.2 ⟨hp, h2, hV0⟩) h1
    rcases Nat.lt_or_ge j r with hjr | hjr
    · have hcop' : Nat.Coprime (sigma 1 (l ^ (a + (a - r + j)))) V := by rw [key1 j hjr]; exact hcop
      exact optlow (a - r + j) (by omega) (by omega) hcop'
    · have hjr' : j = r := by omega
      subst hjr'
      have hcop' : Nat.Coprime (sigma 1 (l ^ (a + a))) V := by rw [key2]; exact hcop
      exact opttop hcop'
  choose! f hf hfd using blocked
  have hmaps : Set.MapsTo f (Finset.range (r + 1) : Set ℕ) (V.primeFactors : Set ℕ) := by
    intro j hj; exact hf j hj
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  have hxr : x < r + 1 := Finset.mem_range.1 hx
  have hyr : y < r + 1 := Finset.mem_range.1 hy
  have hpx := hfd x hx
  have hpy := hfd y hy
  rw [hfxy] at hpx
  have hpf : f y ∈ V.primeFactors := hf y hy
  have hpP : (f y).Prime := (Nat.mem_primeFactors.1 hpf).1
  have hlp : l ≠ f y := by
    intro h; apply hlV; rw [h]; exact (Nat.mem_primeFactors.1 hpf).2.1
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · have := dvd_sigma_diff hl hpP hlp (by omega : 2 * a - r + x < 2 * a - r + y) hpx hpy
    exact hord (f y) hpf _ (by omega) this
  · have := dvd_sigma_diff hl hpP hlp (by omega : 2 * a - r + y < 2 * a - r + x) hpy hpx
    exact hord (f y) hpf _ (by omega) this

end A248008


namespace A248008

/-- **Non-deficient `n = 2^a R` with `v₂(σ R) > a`, via Lemma D(2).** If `gcd(R, σ R) = 1`,
`σ R = 2^J u` with `J > a ≥ 1`, and `2^(2a+1) - 1` is coprime to `R`, then
`m = (2^(2a+1) - 1) σ(R) - 2^a R` is a witness. (`a = 1` is the earlier `2W` theorem.) -/
theorem nondeficient_D2_high {a R J u : ℕ} (ha : 1 ≤ a) (hR : Odd R)
    (hcop : Nat.Coprime R (sigma 1 R)) (hSu : sigma 1 R = 2 ^ J * u) (hu : Odd u) (hJa : a < J)
    (hM : Nat.Coprime (2 ^ (2 * a + 1) - 1) R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  have h2R : ¬ 2 ∣ R := by obtain ⟨k, hk⟩ := hR; omega
  have hR0 : 0 < R := by obtain ⟨k, hk⟩ := hR; omega
  have hcu : sigma 1 R + (2 - 1) * (2 ^ a * R * 1) = 2 ^ a * (2 ^ (J - a) * u + R) := by
    rw [hSu]; have : 2 ^ J = 2 ^ a * 2 ^ (J - a) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hw : ¬ 2 ∣ 2 ^ (J - a) * u + R := by
    have he : Even (2 ^ (J - a) * u) := by
      apply Even.mul_right; exact (Nat.even_pow' (by omega)).2 even_two
    obtain ⟨k, hk⟩ := he.add_odd hR; omega
  have hT : Nat.Coprime (sigma 1 (2 ^ (a + a))) R := by
    rw [sig_two_pow, show a + a + 1 = 2 * a + 1 by omega]; exact hM
  have hpos : 2 ^ a * R * 1 < sigma 1 (2 ^ (a + a)) * sigma 1 R := by
    rw [mul_one, sig_two_pow]
    have h1 : 2 ^ a < 2 ^ (a + a + 1) - 1 := by
      have : 2 ^ a ≤ 2 ^ (a + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2a : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      rw [pow_succ]; omega
    have h2 : R ≤ sigma 1 R := sigma_ge_self hR0
    calc 2 ^ a * R < (2 ^ (a + a + 1) - 1) * R := Nat.mul_lt_mul_of_pos_right h1 hR0
      _ ≤ (2 ^ (a + a + 1) - 1) * sigma 1 R := Nat.mul_le_mul_left _ h2
  have := a248008_lemmaD (l := 2) (a := a) (c := a) (u := 2 ^ (J - a) * u + R) (V := R) (R := 1)
    Nat.prime_two h2R (by norm_num) (Nat.coprime_one_right _) hcop hw hcu hT hpos
  simpa using this

end A248008



def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m else
      if e % 2 = 0 then powModAux fuel (b * b % m) (e / 2) m
      else powModAux fuel (b * b % m) (e / 2) m * b % m

theorem powModAux_spec : ∀ fuel b e m, e < 2 ^ fuel → powModAux fuel b e m = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e m h; simp at h; subst h; simp [powModAux]
  | succ f ih =>
    intro b e m h
    simp only [powModAux]
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he]
      have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih _ _ _ h2, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      by_cases hp : e % 2 = 0
      · rw [if_pos hp]; congr 1; congr 1; omega
      · rw [if_neg hp, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]; congr 1; congr 1; omega

lemma zmod_pow_eq_one_of {p b e : ℕ} (h : b ^ e % p = 1 % p) : ((b : ZMod p) ^ e) = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']; exact h

lemma zmod_pow_ne_one_of {p b e : ℕ} (h : b ^ e % p ≠ 1 % p) : ((b : ZMod p) ^ e) ≠ 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff']; exact h

theorem q61_prime : Nat.Prime 1181274181992449 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 1181274181992449 - 1 = 2 ^ 26 * 17602357 := by norm_num
    rw [hfac] at hdvd
    have h17 : Nat.Prime 17602357 := by norm_num
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    · have := (Nat.prime_dvd_prime_iff_eq hr h17).1 h; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel



theorem M61_prime : Nat.Prime 2305843009213693951 := by
  apply lucas_primality _ (37 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 2305843009213693951 - 1 = 2 * (3 ^ 2 * (5 ^ 2 * (7 * (11 * (13 * (31 * (41 * (61 * (151 * (331 * (1321))))))))))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ p : ℕ, p.Prime → r ∣ p → r = p := fun p hp h => (Nat.prime_dvd_prime_iff_eq hr hp).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) h0; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) (hr.dvd_of_dvd_pow h1); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 5 (by norm_num : Nat.Prime 5) (hr.dvd_of_dvd_pow h2); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 7 (by norm_num : Nat.Prime 7) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h4 | hdvd
    · have := key 11 (by norm_num : Nat.Prime 11) h4; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h5 | hdvd
    · have := key 13 (by norm_num : Nat.Prime 13) h5; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h6 | hdvd
    · have := key 31 (by norm_num : Nat.Prime 31) h6; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h7 | hdvd
    · have := key 41 (by norm_num : Nat.Prime 41) h7; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h8 | hdvd
    · have := key 61 (by norm_num : Nat.Prime 61) h8; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h9 | hdvd
    · have := key 151 (by norm_num : Nat.Prime 151) h9; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h10 | hdvd
    · have := key 331 (by norm_num : Nat.Prime 331) h10; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel
    have := key 1321 (by norm_num : Nat.Prime 1321) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 64 _ _ _ (by norm_num)]; decide +kernel



namespace A248008

theorem mersenne_61 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 30 * 2305843009213693951 ∣
    sigma 1 (m * (2 ^ 30 * 2305843009213693951)) :=
  mers_witness (q := 1181274181992449) M61_prime q61_prime (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- **A248008 for every `n = 2^a p`** (`a ≥ 1`, `p` prime), except possibly when
`p = 2^(2a+1) - 1` is a Mersenne prime with exponent `2a + 1 ≥ 89`. -/
theorem two_pow_mul_prime_all' {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hM : p = 2 ^ (2 * a + 1) - 1 → a ∈ ({1, 2, 3, 6, 8, 9, 15, 30} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- n = 2^(a+1)
    rw [show 2 ^ a * 2 = 2 ^ (a + 1) by ring]
    apply a248008_of_coprime_sigma
    · have : 2 ≤ 2 ^ (a + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [sig_two_pow]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      have : Even (2 ^ (a + 1 + 1)) := (Nat.even_pow' (by omega)).2 even_two
      have h1 : 1 ≤ 2 ^ (a + 1 + 1) := Nat.one_le_two_pow
      intro h; obtain ⟨k, hk⟩ := this; omega
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
  by_cases h4 : 4 ≤ a
  · by_cases hm : p = 2 ^ (2 * a + 1) - 1
    · have hmem := hM hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h <;> subst h <;> (try omega)
      · have : p = 8191 := by rw [hm]; norm_num
        subst this; exact mersenne_13
      · have : p = 131071 := by rw [hm]; norm_num
        subst this; exact mersenne_17
      · have : p = 524287 := by rw [hm]; norm_num
        subst this; exact mersenne_19
      · have : p = 2147483647 := by rw [hm]; norm_num
        subst this; exact mersenne_31
      · have : p = 2305843009213693951 := by rw [hm]; norm_num
        subst this; exact mersenne_61
    · exact two_pow_mul_prime_uniform h4 hp hp2 hm
  · interval_cases a
    · simpa using a248008_two_mul_prime hp
    · have := a248008_four_mul_prime hp; rw [show (2:ℕ) ^ 2 = 4 by norm_num]; exact this
    · have := a248008_8_mul_prime hp; rw [show (2:ℕ) ^ 3 = 8 by norm_num]; exact this

end A248008


theorem prime_13528921548413 : Nat.Prime 13528921548413 := by
  apply lucas_primality _ (2 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 13528921548413 - 1 = 2 ^ 2 * (19 * (73 * (1861 * (1310329)))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 19 (by norm_num : Nat.Prime 19) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 73 (by norm_num : Nat.Prime 73) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 1861 (by norm_num : Nat.Prime 1861) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 1310329 (by norm_num : Nat.Prime 1310329) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_581283643249112959 : Nat.Prime 581283643249112959 := by
  apply lucas_primality _ (6 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 581283643249112959 - 1 = 2 * (3 ^ 2 * (7 * (11 * (31 * (13528921548413))))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) h0; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) (hr.dvd_of_dvd_pow h1); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 7 (by norm_num : Nat.Prime 7) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 11 (by norm_num : Nat.Prime 11) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h4 | hdvd
    · have := key 31 (by norm_num : Nat.Prime 31) h4; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 13528921548413 prime_13528921548413 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_302379100949042568368129 : Nat.Prime 302379100949042568368129 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 302379100949042568368129 - 1 = 2 ^ 12 * (127 * (581283643249112959)) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 127 (by norm_num : Nat.Prime 127) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 581283643249112959 prime_581283643249112959 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 2931542417 - 1 = 2 ^ 4 * (11 * (1913 * (8707))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 11 (by norm_num : Nat.Prime 11) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 1913 (by norm_num : Nat.Prime 1913) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 8707 (by norm_num : Nat.Prime 8707) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_618970019642690137449562111 : Nat.Prime 618970019642690137449562111 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 618970019642690137449562111 - 1 = 2 * (3 * (5 * (17 * (23 * (89 * (353 * (397 * (683 * (2113 * (2931542417)))))))))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) h0; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 5 (by norm_num : Nat.Prime 5) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 17 (by norm_num : Nat.Prime 17) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h4 | hdvd
    · have := key 23 (by norm_num : Nat.Prime 23) h4; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h5 | hdvd
    · have := key 89 (by norm_num : Nat.Prime 89) h5; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h6 | hdvd
    · have := key 353 (by norm_num : Nat.Prime 353) h6; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h7 | hdvd
    · have := key 397 (by norm_num : Nat.Prime 397) h7; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h8 | hdvd
    · have := key 683 (by norm_num : Nat.Prime 683) h8; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h9 | hdvd
    · have := key 2113 (by norm_num : Nat.Prime 2113) h9; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 2931542417 prime_2931542417 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_8841124349969 : Nat.Prime 8841124349969 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 8841124349969 - 1 = 2 ^ 4 * (234749 * (2353877)) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 234749 (by norm_num : Nat.Prime 234749) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 2353877 (by norm_num : Nat.Prime 2353877) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_176822486999381 : Nat.Prime 176822486999381 := by
  apply lucas_primality _ (2 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 176822486999381 - 1 = 2 ^ 2 * (5 * (8841124349969)) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 5 (by norm_num : Nat.Prime 5) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 8841124349969 prime_8841124349969 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_116361065000669961641971653869569 : Nat.Prime 116361065000669961641971653869569 := by
  apply lucas_primality _ (7 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 116361065000669961641971653869569 - 1 = 2 ^ 16 * (3 * (1017199 * (3290509 * (176822486999381)))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 1017199 (by norm_num : Nat.Prime 1017199) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 3290509 (by norm_num : Nat.Prime 3290509) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 176822486999381 prime_176822486999381 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_28059810762433 : Nat.Prime 28059810762433 := by
  apply lucas_primality _ (5 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 28059810762433 - 1 = 2 ^ 6 * (3 * (41 * (53 * (67254877)))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 41 (by norm_num : Nat.Prime 41) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 53 (by norm_num : Nat.Prime 53) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 67254877 (by norm_num : Nat.Prime 67254877) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 162259276829213363391578010288127 - 1 = 2 * (3 * (107 * (6361 * (69431 * (20394401 * (28059810762433)))))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) h0; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 107 (by norm_num : Nat.Prime 107) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 6361 (by norm_num : Nat.Prime 6361) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h4 | hdvd
    · have := key 69431 (by norm_num : Nat.Prime 69431) h4; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h5 | hdvd
    · have := key 20394401 (by norm_num : Nat.Prime 20394401) h5; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 28059810762433 prime_28059810762433 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_1191343507 : Nat.Prime 1191343507 := by
  apply lucas_primality _ (2 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 1191343507 - 1 = 2 * (3 * (71 * (137 ^ 2 * (149)))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) h0; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 71 (by norm_num : Nat.Prime 71) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 137 (by norm_num : Nat.Prime 137) (hr.dvd_of_dvd_pow h3); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 149 (by norm_num : Nat.Prime 149) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_665914612369742571428952832913440769 : Nat.Prime 665914612369742571428952832913440769 := by
  apply lucas_primality _ (3 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 665914612369742571428952832913440769 - 1 = 2 ^ 64 * (30301339 * (1191343507)) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 30301339 (by norm_num : Nat.Prime 30301339) h1; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 1191343507 prime_1191343507 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_77158673929 : Nat.Prime 77158673929 := by
  apply lucas_primality _ (11 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 77158673929 - 1 = 2 ^ 3 * (3 ^ 3 * (7 * (73 * (699053)))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) (hr.dvd_of_dvd_pow h0); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) (hr.dvd_of_dvd_pow h1); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 7 (by norm_num : Nat.Prime 7) h2; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 73 (by norm_num : Nat.Prime 73) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 699053 (by norm_num : Nat.Prime 699053) hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

theorem prime_170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 := by
  apply lucas_primality _ (43 : ℕ)
  · apply zmod_pow_eq_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
  · intro r hr hdvd
    have hfac : 170141183460469231731687303715884105727 - 1 = 2 * (3 ^ 3 * (7 ^ 2 * (19 * (43 * (73 * (127 * (337 * (5419 * (92737 * (649657 * (77158673929))))))))))) := by norm_num
    rw [hfac] at hdvd
    have key : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hr hq).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h0 | hdvd
    · have := key 2 (by norm_num : Nat.Prime 2) h0; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | hdvd
    · have := key 3 (by norm_num : Nat.Prime 3) (hr.dvd_of_dvd_pow h1); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | hdvd
    · have := key 7 (by norm_num : Nat.Prime 7) (hr.dvd_of_dvd_pow h2); subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h3 | hdvd
    · have := key 19 (by norm_num : Nat.Prime 19) h3; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h4 | hdvd
    · have := key 43 (by norm_num : Nat.Prime 43) h4; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h5 | hdvd
    · have := key 73 (by norm_num : Nat.Prime 73) h5; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h6 | hdvd
    · have := key 127 (by norm_num : Nat.Prime 127) h6; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h7 | hdvd
    · have := key 337 (by norm_num : Nat.Prime 337) h7; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h8 | hdvd
    · have := key 5419 (by norm_num : Nat.Prime 5419) h8; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h9 | hdvd
    · have := key 92737 (by norm_num : Nat.Prime 92737) h9; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h10 | hdvd
    · have := key 649657 (by norm_num : Nat.Prime 649657) h10; subst this
      apply zmod_pow_ne_one_of
      rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel
    have := key 77158673929 prime_77158673929 hdvd; subst this
    apply zmod_pow_ne_one_of
    rw [← powModAux_spec 128 _ _ _ (by norm_num)]; decide +kernel

namespace A248008

theorem mersenne_89 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 44 * 618970019642690137449562111 ∣
    sigma 1 (m * (2 ^ 44 * 618970019642690137449562111)) :=
  mers_witness (q := 302379100949042568368129) prime_618970019642690137449562111 prime_302379100949042568368129 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem mersenne_107 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 53 * 162259276829213363391578010288127 ∣
    sigma 1 (m * (2 ^ 53 * 162259276829213363391578010288127)) :=
  mers_witness (q := 116361065000669961641971653869569) prime_162259276829213363391578010288127 prime_116361065000669961641971653869569 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

theorem mersenne_127 : ∃ m : ℕ, 0 < m ∧ m + 2 ^ 63 * 170141183460469231731687303715884105727 ∣
    sigma 1 (m * (2 ^ 63 * 170141183460469231731687303715884105727)) :=
  mers_witness (q := 665914612369742571428952832913440769) prime_170141183460469231731687303715884105727 prime_665914612369742571428952832913440769 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- **A248008 for every `n = 2^a p`** (`a ≥ 1`, `p` prime), except possibly when
`p = 2^(2a+1) - 1` is a Mersenne prime with exponent `2a + 1 > 127`. -/
theorem two_pow_mul_prime_all'' {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hM : p = 2 ^ (2 * a + 1) - 1 → a ∈ ({1, 2, 3, 6, 8, 9, 15, 30, 44, 53, 63} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * p ∣ sigma 1 (m * (2 ^ a * p)) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- n = 2^(a+1)
    rw [show 2 ^ a * 2 = 2 ^ (a + 1) by ring]
    apply a248008_of_coprime_sigma
    · have : 2 ≤ 2 ^ (a + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [sig_two_pow]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      have : Even (2 ^ (a + 1 + 1)) := (Nat.even_pow' (by omega)).2 even_two
      have h1 : 1 ≤ 2 ^ (a + 1 + 1) := Nat.one_le_two_pow
      intro h; obtain ⟨k, hk⟩ := this; omega
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
  by_cases h4 : 4 ≤ a
  · by_cases hm : p = 2 ^ (2 * a + 1) - 1
    · have hmem := hM hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> (try omega)
      · have : p = 8191 := by rw [hm]; norm_num
        subst this; exact mersenne_13
      · have : p = 131071 := by rw [hm]; norm_num
        subst this; exact mersenne_17
      · have : p = 524287 := by rw [hm]; norm_num
        subst this; exact mersenne_19
      · have : p = 2147483647 := by rw [hm]; norm_num
        subst this; exact mersenne_31
      · have : p = 2305843009213693951 := by rw [hm]; norm_num
        subst this; exact mersenne_61
      · have : p = 618970019642690137449562111 := by rw [hm]; norm_num
        subst this; exact mersenne_89
      · have : p = 162259276829213363391578010288127 := by rw [hm]; norm_num
        subst this; exact mersenne_107
      · have : p = 170141183460469231731687303715884105727 := by rw [hm]; norm_num
        subst this; exact mersenne_127
    · exact two_pow_mul_prime_uniform h4 hp hp2 hm
  · interval_cases a
    · simpa using a248008_two_mul_prime hp
    · have := a248008_four_mul_prime hp; rw [show (2:ℕ) ^ 2 = 4 by norm_num]; exact this
    · have := a248008_8_mul_prime hp; rw [show (2:ℕ) ^ 3 = 8 by norm_num]; exact this

end A248008


namespace A248008

/-- **Under GA, A248008 holds for every odd `n`.** (`n ≥ 23` by `of_GA`, the rest by certificates.) -/
theorem odd_of_GA (hG : GA) (n : ℕ) (hn : Odd n) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  by_cases h : 23 ≤ n
  · have := of_GA hG (a := 0) hn h (by simp)
    simpa using this
  · obtain ⟨k, rfl⟩ := hn
    have hk : k < 11 := by omega
    interval_cases k <;> norm_num
    · exact ⟨2, by norm_num, cert_unitary (A := 2 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 3 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 5 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 7 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨4, by norm_num, cert_unitary (A := 3 ^ 2) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 11 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 13 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨9, by norm_num, cert_unitary (A := 3 ^ 3) (B := 5) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 17 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨1, by norm_num, cert_unitary (A := 19 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
    · exact ⟨11, by norm_num, cert_unitary (A := 7 ^ 1) (B := 3) (by norm_num) (by norm_num) (by norm_num)
        (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩

end A248008


namespace A248008

set_option maxHeartbeats 0 in
/-- **Under GA, A248008 holds for every non-deficient `n = 2^a R`** (`R` odd, `2^a ∣ σ R`). -/
theorem nondeficient_of_GA (hG : GA) {a R : ℕ} (hR : Odd R) (hd : 2 ^ a ∣ sigma 1 R) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R)) := by
  by_cases h : 23 ≤ R
  · exact of_GA hG hR h hd
  · obtain ⟨k, rfl⟩ := hR
    have hk : k < 11 := by omega
    interval_cases k
    · -- R = 1
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 0 + 1) = 1 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 1 ∣ sigma 1 (m * 1)
        exact ⟨2, by norm_num, cert_unitary (A := 2 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 3
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 1 + 1) = 4 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 3 ∣ sigma 1 (m * 3)
        exact ⟨1, by norm_num, cert_unitary (A := 3 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 6 ∣ sigma 1 (m * 6)
        exact ⟨4, by norm_num, cert_unitary (A := 2 ^ 3) (B := 3) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 12 ∣ sigma 1 (m * 12)
        exact ⟨18, by norm_num, cert_unitary (A := 3 ^ 3) (B := 8) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 5
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 2 + 1) = 6 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 5 ∣ sigma 1 (m * 5)
        exact ⟨1, by norm_num, cert_unitary (A := 5 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 10 ∣ sigma 1 (m * 10)
        exact ⟨14, by norm_num, cert_unitary (A := 7 ^ 1) (B := 5) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 7
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 3 + 1) = 8 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 7 ∣ sigma 1 (m * 7)
        exact ⟨1, by norm_num, cert_unitary (A := 7 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 14 ∣ sigma 1 (m * 14)
        exact ⟨10, by norm_num, cert_unitary (A := 7 ^ 1) (B := 5) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 28 ∣ sigma 1 (m * 28)
        exact ⟨2, by norm_num, cert_unitary (A := 2 ^ 3) (B := 7) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 56 ∣ sigma 1 (m * 56)
        exact ⟨6, by norm_num, cert_unitary (A := 2 ^ 4) (B := 3) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 9
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 4 + 1) = 13 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 9 ∣ sigma 1 (m * 9)
        exact ⟨4, by norm_num, cert_unitary (A := 3 ^ 2) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 11
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 5 + 1) = 12 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 11 ∣ sigma 1 (m * 11)
        exact ⟨1, by norm_num, cert_unitary (A := 11 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 22 ∣ sigma 1 (m * 22)
        exact ⟨5, by norm_num, cert_unitary (A := 11 ^ 1) (B := 10) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 44 ∣ sigma 1 (m * 44)
        exact ⟨10, by norm_num, cert_unitary (A := 11 ^ 1) (B := 40) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 13
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 6 + 1) = 14 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 13 ∣ sigma 1 (m * 13)
        exact ⟨1, by norm_num, cert_unitary (A := 13 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 26 ∣ sigma 1 (m * 26)
        exact ⟨4, by norm_num, cert_unitary (A := 13 ^ 1) (B := 8) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 15
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 7 + 1) = 24 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 15 ∣ sigma 1 (m * 15)
        exact ⟨9, by norm_num, cert_unitary (A := 3 ^ 3) (B := 5) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 30 ∣ sigma 1 (m * 30)
        exact ⟨18, by norm_num, cert_unitary (A := 3 ^ 3) (B := 5) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 60 ∣ sigma 1 (m * 60)
        exact ⟨52, by norm_num, cert_unitary (A := 13 ^ 1) (B := 15) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 120 ∣ sigma 1 (m * 120)
        exact ⟨16, by norm_num, cert_unitary (A := 2 ^ 7) (B := 15) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 17
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 8 + 1) = 18 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 17 ∣ sigma 1 (m * 17)
        exact ⟨1, by norm_num, cert_unitary (A := 17 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 34 ∣ sigma 1 (m * 34)
        exact ⟨14, by norm_num, cert_unitary (A := 17 ^ 1) (B := 7) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 19
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 9 + 1) = 20 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 19 ∣ sigma 1 (m * 19)
        exact ⟨1, by norm_num, cert_unitary (A := 19 ^ 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 38 ∣ sigma 1 (m * 38)
        exact ⟨12, by norm_num, cert_unitary (A := 19 ^ 1) (B := 8) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 76 ∣ sigma 1 (m * 76)
        exact ⟨8, by norm_num, cert_unitary (A := 2 ^ 5) (B := 19) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
      · exfalso; revert hd; decide
    · -- R = 21
      have ha5 : a ≤ 5 := by
        have h1 := Nat.le_of_dvd (by decide) hd
        by_contra h; push_neg at h
        have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
        have hs : sigma 1 (2 * 10 + 1) = 32 := by decide
        rw [hs] at h1; omega
      interval_cases a
      · show ∃ m : ℕ, 0 < m ∧ m + 21 ∣ sigma 1 (m * 21)
        exact ⟨11, by norm_num, cert_unitary (A := 7 ^ 1) (B := 3) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 42 ∣ sigma 1 (m * 42)
        exact ⟨22, by norm_num, cert_unitary (A := 11 ^ 1) (B := 21) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 84 ∣ sigma 1 (m * 84)
        exact ⟨44, by norm_num, cert_unitary (A := 11 ^ 1) (B := 21) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 168 ∣ sigma 1 (m * 168)
        exact ⟨152, by norm_num, cert_unitary (A := 19 ^ 1) (B := 21) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 336 ∣ sigma 1 (m * 336)
        exact ⟨72, by norm_num, cert_unitary (A := 2 ^ 7) (B := 7) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩
      · show ∃ m : ℕ, 0 < m ∧ m + 672 ∣ sigma 1 (m * 672)
        exact ⟨90, by norm_num, cert_unitary (A := 2 ^ 6) (B := 5) (by norm_num) (by norm_num) (by norm_num)
          (by rw [sigma_one_apply_prime_pow (by norm_num)]; decide +kernel)⟩

/-- **Under GA, every counterexample to A248008 is deficient**: an even `n = 2^a R` (`R` odd) with
`2^a ∤ σ(R)`. -/
theorem counterexample_deficient_of_GA (hG : GA) {a R : ℕ} (hR : Odd R)
    (hno : ¬ ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * R ∣ sigma 1 (m * (2 ^ a * R))) :
    1 ≤ a ∧ ¬ 2 ^ a ∣ sigma 1 R := by
  refine ⟨?_, fun hd => hno (nondeficient_of_GA hG hR hd)⟩
  by_contra h0; push_neg at h0
  have : a = 0 := by omega
  subst this
  exact hno (nondeficient_of_GA hG hR (by simp))

end A248008


namespace A248008

/-- Exponent-raising witness for `n = 14 q` with `q ≡ 3 (mod 4)`: with `d' ∣ 57 (q + 1)`,
`4 ∣ d'`, `7 ∤ d' - 2q`, `q ∤ d'` and `d' > 2q`, the number `m = 7 (d' - 2q)` works, certified by the
unitary divisor `2² · 7² · q` of `m n`. -/
lemma fourteen_q_core {q d' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq7 : q ≠ 7)
    (hd : d' ∣ 57 * (q + 1)) (h4 : 4 ∣ d') (h7 : ¬ 7 ∣ d' - 2 * q) (hqd : ¬ q ∣ d')
    (hgt : 2 * q < d') :
    ∃ m : ℕ, 0 < m ∧ m + 14 * q ∣ sigma 1 (m * (14 * q)) := by
  have hqo : Odd q := hq.odd_of_ne_two hq2
  set t := d' - 2 * q with ht
  have ht2 : t % 4 = 2 := by obtain ⟨k, hk⟩ := h4; obtain ⟨r, hr⟩ := hqo; omega
  obtain ⟨t1, ht1⟩ : ∃ t1, t = 2 * t1 := ⟨t / 2, by omega⟩
  have ht1o : Odd t1 := ⟨t1 / 2, by omega⟩
  refine ⟨7 * t, by omega, ?_⟩
  have hqt : ¬ q ∣ t := by
    intro h
    have : q ∣ t + 2 * q := Nat.dvd_add h (dvd_mul_left q 2)
    rw [show t + 2 * q = d' by omega] at this; exact hqd this
  have h7t1 : ¬ 7 ∣ t1 := fun h => h7 (by rw [ht1]; exact Dvd.dvd.mul_left h 2)
  have hqt1 : ¬ q ∣ t1 := fun h => hqt (by rw [ht1]; exact Dvd.dvd.mul_left h 2)
  apply cert_unitary (A := 196) (B := q)
  · exact (Nat.Prime.coprime_iff_not_dvd hq).2 (by
      intro h; have : q ∣ 2 ^ 2 * 7 ^ 2 := by norm_num; exact h
      rcases (Nat.Prime.dvd_mul hq).1 this with h' | h'
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h'))
      · exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h'))) |>.symm
  · rw [ht1]; exact ⟨t1, by ring⟩
  · have e : 7 * t * (14 * q) / (196 * q) = t1 := by
      rw [ht1, show 7 * (2 * t1) * (14 * q) = (196 * q) * t1 by ring]
      exact Nat.mul_div_cancel_left _ (by have := hq.pos; omega)
    rw [e]
    apply Nat.Coprime.mul_left
    · rw [show (196 : ℕ) = 2 ^ 2 * 7 ^ 2 by norm_num]
      apply Nat.Coprime.mul_left
      · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
          (by obtain ⟨k, hk⟩ := ht1o; omega))
      · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7t1)
    · exact (Nat.Prime.coprime_iff_not_dvd hq).2 hqt1
  · have hs196 : sigma 1 196 = 399 := by decide
    rw [hs196, sig_prime' hq]
    have : 7 * t + 14 * q = 7 * d' := by omega
    rw [this]
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by rw [show 399 * (q + 1) = 7 * (57 * (q + 1)) by ring, hk]; ring⟩

/-- **A248008 for every `n = 14 q` with `q ≡ 3 (mod 4)`** (`q` prime). -/
theorem fourteen_q_three_mod_four {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ∃ m : ℕ, 0 < m ∧ m + 14 * q ∣ sigma 1 (m * (14 * q)) := by
  have hq2 : q ≠ 2 := by omega
  by_cases h7' : q = 7
  · subst h7'
    exact ⟨14, by norm_num, by decide +kernel⟩
  have hq7 : q ≠ 7 := h7'
  by_cases h3 : q = 3
  · subst h3
    exact ⟨22, by norm_num, by decide +kernel⟩
  by_cases h19 : q = 19
  · subst h19
    exact ⟨54, by norm_num, by decide +kernel⟩
  have h4q : 4 ∣ q + 1 := ⟨(q + 1) / 4, by omega⟩
  by_cases hq71 : q % 7 = 1
  · apply fourteen_q_core (d' := 19 * (q + 1)) hq hq2 hq7 ⟨3, by ring⟩
      (Dvd.dvd.mul_left h4q 19)
    · intro h; omega
    · intro h
      rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
      · have : q ≤ 19 := Nat.le_of_dvd (by norm_num) h'
        interval_cases q <;> simp_all (config := {decide := true})
      · have : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 h'
        exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    · omega
  · apply fourteen_q_core (d' := 57 * (q + 1)) hq hq2 hq7 dvd_rfl (Dvd.dvd.mul_left h4q 57)
    · intro h; omega
    · intro h
      rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
      · have : q ≤ 57 := Nat.le_of_dvd (by norm_num) h'
        interval_cases q <;> simp_all (config := {decide := true})
      · have : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 h'
        exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    · omega

end A248008


namespace A248008

/-- If `x ≡ 3 (mod 4)` then `4 ∣ σ(x)`: pair each divisor `d` with `x / d`; their residues mod 4
are `1` and `3`, and `x` is not a square. -/
theorem four_dvd_sigma_of_three_mod_four {x : ℕ} (hx : x % 4 = 3) : 4 ∣ sigma 1 x := by
  have hx0 : x ≠ 0 := by omega
  have key : ∀ d ∈ x.divisors, ((d : ZMod 4) + ((x / d : ℕ) : ZMod 4)) = 0 := by
    intro d hd
    have hdx : d ∣ x := Nat.dvd_of_mem_divisors hd
    obtain ⟨e, he⟩ := hdx
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hxe : x / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
    rw [hxe, ← Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _)]
    have h3 : (d % 4) * (e % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← he, hx]
    have : (d + e) % 4 = 0 := by
      have hd4 : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have he4 : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [Nat.add_mod]
      interval_cases (d % 4) <;> interval_cases (e % 4) <;> simp_all
    omega
  have hsum : ((sigma 1 x : ℕ) : ZMod 4) = 0 := by
    rw [sigma_one_apply, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => x / d) ?_ ?_ ?_ ?_
    · intro d hd; exact key d hd
    · intro d hd _ heq
      have hdx : d ∣ x := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have : d * d = x := by
        have := Nat.div_mul_cancel hdx; rw [heq] at this; exact this
      have hsq : (d * d) % 4 ≠ 3 := by
        have : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
        rw [Nat.mul_mod]; interval_cases (d % 4) <;> simp
      exact hsq (by rw [this]; exact hx)
    · intro d hd
      exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hx0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hx0
  exact (ZMod.natCast_eq_zero_iff _ _).1 hsum

/-- **A248008 for every `n = 14 q` with `q ≡ 1 (mod 4)`** (`q` prime): `m = 14 (q + 2)`.
Here `m n = 4 · q · 49 (q + 2)`, `m + n = 28 (q + 1)`, and `4 ∣ σ(49 (q+2))` since `49 (q+2) ≡ 3 (mod 4)`. -/
theorem fourteen_q_one_mod_four {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) :
    ∃ m : ℕ, 0 < m ∧ m + 14 * q ∣ sigma 1 (m * (14 * q)) := by
  have hq2 : q ≠ 2 := by omega
  have hq7 : q ≠ 7 := by omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  refine ⟨14 * (q + 2), by omega, ?_⟩
  have e : 14 * (q + 2) * (14 * q) = 4 * q * (49 * (q + 2)) := by ring
  have c1 : Nat.Coprime 4 q := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have c2 : Nat.Coprime (4 * q) (49 * (q + 2)) := by
    apply Nat.Coprime.mul_left
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    · rw [Nat.Prime.coprime_iff_not_dvd hq]
      intro h
      rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
      · have : q ∣ 7 ^ 2 := by norm_num; exact h'
        exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow this))
      · have : q ∣ 2 := (Nat.dvd_add_right (dvd_refl q)).1 h'
        have := Nat.le_of_dvd (by norm_num) this; omega
  rw [e, isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    sig_prime' hq]
  have hs4 : sigma 1 4 = 7 := by decide
  rw [hs4]
  obtain ⟨k, hk⟩ := four_dvd_sigma_of_three_mod_four (x := 49 * (q + 2)) (by omega)
  rw [hk]
  exact ⟨k, by ring⟩

/-- **A248008 for every `n = 14 q`** (`q` prime), unconditionally. -/
theorem fourteen_q {q : ℕ} (hq : q.Prime) :
    ∃ m : ℕ, 0 < m ∧ m + 14 * q ∣ sigma 1 (m * (14 * q)) := by
  rcases hq.eq_two_or_odd' with rfl | hodd
  · exact ⟨2, by norm_num, by decide⟩
  · have : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    rcases this with h | h
    · exact fourteen_q_one_mod_four hq h
    · exact fourteen_q_three_mod_four hq h

end A248008
