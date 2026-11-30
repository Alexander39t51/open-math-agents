import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A248008: the general merge theorem

`merge_one`: let `n = E · x · V` with `x` an odd prime, `x ∤ E V`, `gcd(V, E) = 1`. If
`x ∣ σ(V)`, `2 ∣ σ(V)`, `gcd(V, σ(V) · (x² + x + 1)) = 1` and `2E ≤ x`, then `n` has a witness:
`m = (x² + x + 1) σ(V) / 2^i - n` for `i = 0` or `i = 1`.

Nothing is assumed about `E` beyond coprimality and size, so this covers numbers with any
number of prime factors, odd or even.  No auxiliary prime, no Goldbach-type input.
-/

open ArithmeticFunction

namespace A248008

lemma sigma_prime_sq {x : ℕ} (hx : x.Prime) : sigma 1 (x ^ 2) = x ^ 2 + x + 1 := by
  rw [sigma_one_apply_prime_pow hx]
  simp [Finset.sum_range_succ]
  ring

/-- Core certificate: `D ∣ σ(x²) σ(V)`, `x ∣ D`, `x² ∤ D - n`, `gcd(D, V) = 1` give `m = D - n`. -/
theorem merge_core {E x V D : ℕ} (hx : x.Prime) (hxE : ¬ x ∣ E) (hxV : ¬ x ∣ V)
    (hVE : Nat.Coprime V E) (hlt : E * x * V < D)
    (hDd : D ∣ (x ^ 2 + x + 1) * sigma 1 V) (hxD : x ∣ D)
    (hx2 : ¬ x ^ 2 ∣ D - E * x * V) (hDV : Nat.Coprime D V) :
    ∃ m : ℕ, 0 < m ∧ m + E * x * V ∣ sigma 1 (m * (E * x * V)) := by
  set n := E * x * V with hn
  refine ⟨D - n, by omega, ?_⟩
  have hxn : x ∣ n := ⟨E * V, by rw [hn]; ring⟩
  obtain ⟨w, hw⟩ : x ∣ D - n := Nat.dvd_sub hxD hxn
  have hxw : ¬ x ∣ w := by
    rintro ⟨u, rfl⟩
    exact hx2 ⟨u, by rw [hw]; ring⟩
  have hmV : Nat.Coprime (D - n) V := by
    have e : D - n + E * x * V = D := by omega
    rw [← Nat.coprime_add_mul_right_left (D - n) V (E * x), e]
    exact hDV
  have hwV : Nat.Coprime w V := by
    rw [hw] at hmV; exact Nat.Coprime.coprime_mul_left hmV
  have cxE : Nat.Coprime x E := (hx.coprime_iff_not_dvd).2 hxE
  have cxV : Nat.Coprime x V := (hx.coprime_iff_not_dvd).2 hxV
  have cxw : Nat.Coprime x w := (hx.coprime_iff_not_dvd).2 hxw
  have key : (D - n) * n = x ^ 2 * V * (E * w) := by rw [hw, hn]; ring
  have c1 : Nat.Coprime (x ^ 2 * V) (E * w) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right cxE cxw))
      (Nat.Coprime.mul_right hVE hwV.symm)
  have c2 : Nat.Coprime (x ^ 2) V := Nat.Coprime.pow_left _ cxV
  rw [key, isMultiplicative_sigma.map_mul_of_coprime c1,
    isMultiplicative_sigma.map_mul_of_coprime c2, sigma_prime_sq hx,
    show D - n + n = D by omega]
  exact hDd.mul_right _

/-- **General merge theorem (one merged prime).** -/
theorem merge_one {E x V : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hxE : ¬ x ∣ E)
    (hxV : ¬ x ∣ V) (hVE : Nat.Coprime V E) (hxs : x ∣ sigma 1 V) (h2s : 2 ∣ sigma 1 V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hVx : Nat.Coprime V (x ^ 2 + x + 1))
    (hsize : 2 * (E * x * V) < (x ^ 2 + x + 1) * sigma 1 V) :
    ∃ m : ℕ, 0 < m ∧ m + E * x * V ∣ sigma 1 (m * (E * x * V)) := by
  obtain ⟨h, hh⟩ := h2s
  have hxh : x ∣ h := by
    rw [hh] at hxs
    exact ((hx.dvd_mul).1 hxs).resolve_left
      (fun h2 => hx2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 h2))
  have hVh : Nat.Coprime V h := Nat.Coprime.coprime_dvd_right ⟨2, by rw [hh]; ring⟩ hVs
  have e01 : (x ^ 2 + x + 1) * sigma 1 V = 2 * ((x ^ 2 + x + 1) * h) := by rw [hh]; ring
  have hlt1 : E * x * V < (x ^ 2 + x + 1) * h := by omega
  have hd1 : (x ^ 2 + x + 1) * h ∣ (x ^ 2 + x + 1) * sigma 1 V := ⟨2, by rw [e01]; ring⟩
  by_cases hA : x ^ 2 ∣ (x ^ 2 + x + 1) * sigma 1 V - E * x * V
  · -- use D₁ = (x² + x + 1) σ(V) / 2
    refine merge_core hx hxE hxV hVE hlt1 hd1 (Dvd.dvd.mul_left hxh _) ?_
      (Nat.Coprime.mul_left hVx.symm hVh.symm)
    intro hB
    obtain ⟨k0, hk0⟩ := hA
    obtain ⟨k1, hk1⟩ := hB
    have hn2 : x ^ 2 ∣ E * x * V := by
      refine ⟨k0 - 2 * k1, ?_⟩
      rw [Nat.mul_sub, show x ^ 2 * (2 * k1) = 2 * (x ^ 2 * k1) by ring, ← hk0, ← hk1]
      omega
    have hxEV : x ∣ E * V := by
      have : x * x ∣ x * (E * V) := by
        have e : x * (E * V) = E * x * V := by ring
        rw [e, ← pow_two]; exact hn2
      exact Nat.dvd_of_mul_dvd_mul_left hx.pos this
    rcases (hx.dvd_mul).1 hxEV with h' | h'
    · exact hxE h'
    · exact hxV h'
  · -- use D₀ = (x² + x + 1) σ(V)
    exact merge_core hx hxE hxV hVE (by omega) dvd_rfl (Dvd.dvd.mul_left hxs _) hA
      (Nat.Coprime.mul_left hVx.symm hVs.symm)

/-- **Corollary: collision pairs.** If `x ∣ y + 1` for odd primes `x, y`, then `n = E x y` has a
witness for every `E ≤ x / 2` coprime to `y` (`E` arbitrary otherwise). -/
theorem merge_pair {E x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hx2 : x ≠ 2) (hy2 : y ≠ 2)
    (hE : 0 < E) (hxy : x ∣ y + 1) (hEx : 2 * E ≤ x) (hyE : ¬ y ∣ E) :
    ∃ m : ℕ, 0 < m ∧ m + E * x * y ∣ sigma 1 (m * (E * x * y)) := by
  have hx3 : 3 ≤ x := by
    have := hx.two_le; omega
  have hsy : sigma 1 y = y + 1 := by rw [sigma_one_apply, hy.sum_divisors]
  have hxley : x ≤ y + 1 := Nat.le_of_dvd (by omega) hxy
  have hyne : y ≠ x := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_refl y)).1 hxy
    have := Nat.le_of_dvd one_pos this
    omega
  have hyodd : Odd y := hy.odd_of_ne_two hy2
  have hxy' : ¬ x ∣ y := fun h => hyne ((Nat.prime_dvd_prime_iff_eq hx hy).1 h).symm
  have hxE : ¬ x ∣ E := fun h => by
    have := Nat.le_of_dvd hE h; omega
  refine merge_one hx hx2 hxE hxy' ((hy.coprime_iff_not_dvd).2 hyE) (hsy ▸ hxy) ?_ ?_ ?_ ?_
  · rw [hsy]; obtain ⟨k, hk⟩ := hyodd; exact ⟨k + 1, by omega⟩
  · rw [hsy]; exact (hy.coprime_iff_not_dvd).2 (fun h => by
      have := (Nat.dvd_add_right (dvd_refl y)).1 h
      have := Nat.le_of_dvd one_pos this
      have := hy.two_le; omega)
  · -- y ∤ x² + x + 1
    refine (hy.coprime_iff_not_dvd).2 ?_
    intro hd
    obtain ⟨t, ht⟩ := hxy          -- y + 1 = x t
    obtain ⟨j, hj⟩ := hd           -- x² + x + 1 = y j
    -- x ∣ j + 1
    have hxj : x ∣ j + 1 := by
      have h1 : x ∣ (y + 1) * j := ⟨t * j, by rw [ht]; ring⟩
      have h2 : (y + 1) * j = x * (x + 1) + (j + 1) := by nlinarith
      rw [h2] at h1
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 h1
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp at hj
      · exact h0
    have ht2 : 2 ≤ t := by
      rcases Nat.lt_or_ge t 2 with h | h
      · interval_cases t
        · omega
        · have : y + 1 = x := by omega
          have hyx : y < x := by omega
          -- then x = y + 1 with both odd: impossible
          obtain ⟨k, hk⟩ := hyodd
          have hxodd : Odd x := hx.odd_of_ne_two hx2
          obtain ⟨l, hl⟩ := hxodd
          omega
      · exact h
    -- y ≥ 2x - 1, so y j = x² + x + 1 forces j ≤ x; with x ∣ j + 1, j = x - 1
    have hyge : 2 * x ≤ y + 1 := by nlinarith
    have hjle : j + 1 ≤ x := by
      by_contra hc
      rw [not_le] at hc
      have : y * j ≥ (2 * x - 1) * x := Nat.mul_le_mul (by omega) (by omega)
      have e : (2 * x - 1) * x = 2 * x * x - x := by
        rw [Nat.sub_mul]; ring_nf
      nlinarith
    have hjx : j + 1 = x := by
      obtain ⟨u, hu⟩ := hxj
      have hu1 : u = 1 := by
        rcases Nat.lt_or_ge u 1 with h | h
        · have : u = 0 := by omega
          subst this; omega
        · rcases Nat.lt_or_ge u 2 with h' | h'
          · omega
          · nlinarith
      subst hu1; omega
    -- y (x - 1) = x² + x + 1 = (x - 1)(x + 2) + 3, so x - 1 ∣ 3
    have hj' : j = x - 1 := by omega
    have h3 : x - 1 ∣ 3 := by
      have h1 : x - 1 ∣ y * j := ⟨y, by rw [hj']; ring⟩
      have h2 : y * j = (x - 1) * (x + 2) + 3 := by
        rw [← hj]
        have : x = (x - 1) + 1 := by omega
        generalize x - 1 = z at *
        subst this; ring
      rw [h2] at h1
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 h1
    have := Nat.le_of_dvd (by norm_num) h3
    have hx4 : x ≤ 4 := by omega
    interval_cases x
    · -- x = 3: y j = 13, j = 2
      omega
    · exact absurd hx (by norm_num)
  · rw [hsy]
    have hEy : 2 * (E * x * y) ≤ x * x * y := by
      calc 2 * (E * x * y) = (2 * E) * (x * y) := by ring
        _ ≤ x * (x * y) := Nat.mul_le_mul_right _ hEx
        _ = x * x * y := by ring
    have e : (x ^ 2 + x + 1) * (y + 1) = x * x * y + (x ^ 2 + x * y + x + y + 1) := by ring
    omega

/-- **Three primes with a collision.** Let `x, y, z` be distinct primes, `x` and `y` odd, with
`x ∣ (y + 1)(z + 1)`, no collision between `y` and `z` (`y ∤ z + 1`, `z ∤ y + 1`) and
`y, z ∤ x² + x + 1`. Then `n = E x y z` has a witness for every `E ≤ x / 2` coprime to `y z`. -/
theorem merge_triple {E x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hx2 : x ≠ 2) (hy2 : y ≠ 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hE : 0 < E) (hEx : 2 * E ≤ x) (hyE : ¬ y ∣ E) (hzE : ¬ z ∣ E)
    (hcol : x ∣ (y + 1) * (z + 1)) (hyz1 : ¬ y ∣ z + 1) (hzy1 : ¬ z ∣ y + 1)
    (hyq : ¬ y ∣ x ^ 2 + x + 1) (hzq : ¬ z ∣ x ^ 2 + x + 1) :
    ∃ m : ℕ, 0 < m ∧ m + E * x * (y * z) ∣ sigma 1 (m * (E * x * (y * z))) := by
  have cyz : Nat.Coprime y z := (Nat.coprime_primes hy hz).2 hyz
  have hs : sigma 1 (y * z) = (y + 1) * (z + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cyz, sigma_one_apply, sigma_one_apply,
      hy.sum_divisors, hz.sum_divisors]
  have hxE : ¬ x ∣ E := fun h => by
    have := Nat.le_of_dvd hE h; omega
  have hxV : ¬ x ∣ y * z := fun h => by
    rcases (hx.dvd_mul).1 h with h | h
    · exact hxy ((Nat.prime_dvd_prime_iff_eq hx hy).1 h)
    · exact hxz ((Nat.prime_dvd_prime_iff_eq hx hz).1 h)
  have hyy : ¬ y ∣ y + 1 := fun h => by
    have := (Nat.dvd_add_right (dvd_refl y)).1 h
    have := Nat.le_of_dvd one_pos this
    have := hy.two_le; omega
  have hzz : ¬ z ∣ z + 1 := fun h => by
    have := (Nat.dvd_add_right (dvd_refl z)).1 h
    have := Nat.le_of_dvd one_pos this
    have := hz.two_le; omega
  have cy : ∀ {u : ℕ}, ¬ y ∣ u → Nat.Coprime y u := fun h => (hy.coprime_iff_not_dvd).2 h
  have cz : ∀ {u : ℕ}, ¬ z ∣ u → Nat.Coprime z u := fun h => (hz.coprime_iff_not_dvd).2 h
  refine merge_one hx hx2 hxE hxV (Nat.Coprime.mul_left (cy hyE) (cz hzE)) (hs ▸ hcol) ?_ ?_ ?_ ?_
  · rw [hs]
    obtain ⟨k, hk⟩ := hy.odd_of_ne_two hy2
    exact Dvd.dvd.mul_right ⟨k + 1, by omega⟩ _
  · rw [hs]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_right (cy hyy) (cy hyz1))
      (Nat.Coprime.mul_right (cz hzy1) (cz hzz))
  · exact Nat.Coprime.mul_left (cy hyq) (cz hzq)
  · rw [hs]
    have hy0 := hy.pos
    have hz0 := hz.pos
    have h1 : 2 * (E * x * (y * z)) ≤ x * x * (y * z) := by
      calc 2 * (E * x * (y * z)) = (2 * E) * (x * (y * z)) := by ring
        _ ≤ x * (x * (y * z)) := Nat.mul_le_mul_right _ hEx
        _ = x * x * (y * z) := by ring
    have h2 : x * x * (y * z) < (x ^ 2 + x + 1) * ((y + 1) * (z + 1)) := by
      have hyz' : y * z < (y + 1) * (z + 1) := by nlinarith
      have hxx : x * x ≤ x ^ 2 + x + 1 := by nlinarith
      calc x * x * (y * z) < x * x * ((y + 1) * (z + 1)) :=
            Nat.mul_lt_mul_of_pos_left hyz' (Nat.mul_pos hx.pos hx.pos)
        _ ≤ (x ^ 2 + x + 1) * ((y + 1) * (z + 1)) := Nat.mul_le_mul_right _ hxx
    omega

end A248008

#print axioms A248008.merge_one
#print axioms A248008.merge_pair
#print axioms A248008.merge_triple
