import PQRCore

/-!
# A248008: the switching theorem (any number of critical primes)

`n = E · R̄ · K · V`, where `R̄ = ∏ y ∈ R` is a product of distinct primes dividing
`D = R̄ · U ∣ σ(K²) σ(V)` exactly once.  Each `y ∈ R` can be handled in two ways:

* left in the free cofactor: `m + n = D`;
* moved to `V` with `y` divided out of `D`: `m + n = D (y + 1) / y`.

The `|R| + 1` values of `m + n` obtained by switching at most one `y` differ pairwise by
`D / y` or by `D (y' - y) / (y y')`.  Hence a critical prime `x ∣ K` (with `x ∤ y' - y`, e.g.
`x > max R`) can kill at most one of them, and `|X| ≤ |R|` critical primes cannot kill all.

Unlike the pigeonhole on divisors of `L`, the number of options grows with `n`.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 2000000 in
theorem switch_merge {E K V U : ℕ} (X R : Finset ℕ)
    (hRp : ∀ y ∈ R, y.Prime) (hXp : ∀ x ∈ X, x.Prime) (hcard : X.card ≤ R.card)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hRK : ∀ y ∈ R, Nat.Coprime y K) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hRE : ∀ y ∈ R, Nat.Coprime y E) (hR1V : ∀ y ∈ R, Nat.Coprime (y + 1) V)
    (hRU : ∀ y ∈ R, ¬ y ∣ U)
    (hDd : (∏ y ∈ R, y) * U ∣ sigma 1 (K ^ 2) * sigma 1 V)
    (hKU : K ∣ U) (hUV : Nat.Coprime U V)
    (hlt : E * (∏ y ∈ R, y) * K * V < (∏ y ∈ R, y) * U)
    (hprimes : ∀ x : ℕ, x.Prime → x ∣ K → x ∈ X ∨ x ^ 2 ∣ U)
    (hsq : ∀ x : ℕ, x.Prime → x ∣ K → ¬ x ^ 2 ∣ E * (∏ y ∈ R, y) * K * V)
    (hXK : ∀ x ∈ X, x ∣ K)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' → ¬ x ∣ y' - y) :
    ∃ m : ℕ, 0 < m ∧
      m + E * (∏ y ∈ R, y) * K * V ∣ sigma 1 (m * (E * (∏ y ∈ R, y) * K * V)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hP] at hDd hlt hsq ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = E * P * K * V := ⟨_, rfl⟩
  rw [← hn] at hlt hsq ⊢
  have hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ n := fun x hx => hsq x (hXp x hx) (hXK x hx)
  -- products with one prime removed
  have hPy : ∀ y ∈ R, y * ∏ z ∈ R.erase y, z = P := fun y hy => by
    rw [hP]; exact Finset.mul_prod_erase R (fun z => z) hy
  -- the switched options
  have hoy : ∀ y ∈ R, (∏ z ∈ R.erase y, z) * U * (y + 1) = P * U + (∏ z ∈ R.erase y, z) * U :=
    fun y hy => by rw [← hPy y hy]; ring
  have hle : ∀ y ∈ R, n ≤ (∏ z ∈ R.erase y, z) * U * (y + 1) := fun y hy => by
    rw [hoy y hy]; omega
  -- base against a switched option
  have ex0 : ∀ x ∈ X, ∀ y ∈ R, x ^ 2 ∣ P * U - n →
      x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * (y + 1) - n → False := by
    intro x hx y hy h1 h2
    have h3 := excl (hoy y hy) hlt.le h1 h2
    have h4 : x ^ 2 ∣ P * U := by
      rw [← hPy y hy, mul_assoc]; exact h3.mul_left y
    exact sat h4 (hXn x hx) hlt.le h1
  -- two switched options
  have ex1 : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' →
      x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * (y + 1) - n →
      x ^ 2 ∣ (∏ z ∈ R.erase y', z) * U * (y' + 1) - n → False := by
    intro x hx y hy y' hy' hlt' h1 h2
    have hxp := hXp x hx
    have hy'e : y' ∈ R.erase y := Finset.mem_erase.2 ⟨by omega, hy'⟩
    have hye : y ∈ R.erase y' := Finset.mem_erase.2 ⟨by omega, hy⟩
    obtain ⟨P2, hP2⟩ : ∃ P2, P2 = ∏ z ∈ (R.erase y).erase y', z := ⟨_, rfl⟩
    have e1 : ∏ z ∈ R.erase y, z = y' * P2 := by
      rw [hP2]; exact (Finset.mul_prod_erase (R.erase y) (fun z => z) hy'e).symm
    have e2 : ∏ z ∈ R.erase y', z = y * P2 := by
      rw [hP2, Finset.erase_right_comm]
      exact (Finset.mul_prod_erase (R.erase y') (fun z => z) hye).symm
    rw [e1] at h1
    rw [e2] at h2
    obtain ⟨d, rfl⟩ : ∃ d, y' = y + d := ⟨y' - y, by omega⟩
    have hT : (y + d) * P2 * U * (y + 1) = y * P2 * U * (y + d + 1) + d * (P2 * U) := by ring
    have hle2 : n ≤ y * P2 * U * (y + d + 1) := by
      have := hle (y + d) hy'
      rw [e2] at this; exact this
    have h3 := excl hT hle2 h2 h1
    have hxd : ¬ x ∣ d := by
      have := hXR x hx y hy (y + d) hy' hlt'
      rwa [Nat.add_sub_cancel_left] at this
    have h4 : x ^ 2 ∣ P2 * U := sq_dvd_of_mul hxp hxd h3
    have h5 : x ^ 2 ∣ y * P2 * U * (y + d + 1) := by
      rw [show y * P2 * U * (y + d + 1) = (y * (y + d + 1)) * (P2 * U) by ring]
      exact h4.mul_left _
    exact sat h5 (hXn x hx) hle2 h2
  -- coprimality facts
  have cKP : Nat.Coprime K P := by
    rw [hP]; exact Nat.Coprime.prod_right (fun y hy => (hRK y hy).symm)
  have cVP : Nat.Coprime V P := by
    rw [hP]; exact Nat.Coprime.prod_right (fun y hy => (hRV y hy).symm)
  -- a certificate whose value of `m + n` is not killed by any `x ∈ X` is valid
  have hwK : ∀ D : ℕ, U ∣ D → n ≤ D → (∀ x ∈ X, ¬ x ^ 2 ∣ D - n) →
      ∀ w, D - n = K * w → Nat.Coprime w K := by
    intro D hUD hnD hgood w hw
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have hkill : p ^ 2 ∣ D - n := by
      rw [hw, pow_two]; exact Nat.mul_dvd_mul hpK hpw
    rcases hprimes p hp hpK with hpX | hpU
    · exact hgood p hpX hkill
    · exact sat (hpU.trans hUD) (hsq p hp hpK) hnD hkill
  by_cases h0 : ∀ x ∈ X, ¬ x ^ 2 ∣ P * U - n
  · -- the base option works
    have := merge_KE_core (E := E * P) (K := K) (V := V) (D := P * U) hKV
      (Nat.Coprime.mul_right hKE cKP) (Nat.Coprime.mul_right hVE cVP)
      (by rw [← hn]; exact hlt) hDd (hKU.mul_left P)
      (by rw [← hn]; exact hwK (P * U) (dvd_mul_left U P) hlt.le h0)
      (Nat.Coprime.mul_left cVP.symm hUV)
    rwa [← hn] at this
  · -- some `x₀` kills the base option; pigeonhole on the switched options
    have h0' : ∃ x0 ∈ X, x0 ^ 2 ∣ P * U - n := by
      by_contra hcon
      exact h0 (fun x hx hk => hcon ⟨x, hx, hk⟩)
    obtain ⟨x0, hx0, hk0⟩ := h0'
    have hgood : ∃ y ∈ R, ∀ x ∈ X.erase x0,
        ¬ x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * (y + 1) - n := by
      by_contra hno
      have hall : ∀ y ∈ R, ∃ x, x ∈ X.erase x0 ∧
          x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * (y + 1) - n := by
        intro y hy
        by_contra hcon
        exact hno ⟨y, hy, fun x hx hbad => hcon ⟨x, hx, hbad⟩⟩
      choose! f hf using hall
      have hc : R.card ≤ (X.erase x0).card := by
        refine Finset.card_le_card_of_injOn f (fun y hy => (hf y hy).1) ?_
        intro y hy y' hy' hEq
        have hi := hf y (Finset.mem_coe.1 hy)
        have hj := hf y' (Finset.mem_coe.1 hy')
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · exact ex1 (f y) (Finset.mem_of_mem_erase hi.1) y (Finset.mem_coe.1 hy) y'
            (Finset.mem_coe.1 hy') hl hi.2 (hEq ▸ hj.2)
        · exact ex1 (f y') (Finset.mem_of_mem_erase hj.1) y' (Finset.mem_coe.1 hy') y
            (Finset.mem_coe.1 hy) hl hj.2 (hEq ▸ hi.2)
      have hce : (X.erase x0).card = X.card - 1 := Finset.card_erase_of_mem hx0
      have hXpos : 0 < X.card := Finset.card_pos.2 ⟨x0, hx0⟩
      omega
    obtain ⟨y, hy, hgy⟩ := hgood
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ z ∈ R.erase y, z := ⟨_, rfl⟩
    rw [← hQ] at hgy
    have hyQ : y * Q = P := by rw [hQ]; exact hPy y hy
    have hyp := hRp y hy
    have hgoodX : ∀ x ∈ X, ¬ x ^ 2 ∣ Q * U * (y + 1) - n := by
      intro x hx
      by_cases hxx : x = x0
      · subst hxx
        intro hk
        exact ex0 x hx y hy hk0 (by rw [← hQ]; exact hk)
      · exact hgy x (Finset.mem_erase.2 ⟨hxx, hx⟩)
    have hnD : n ≤ Q * U * (y + 1) := by rw [hQ]; exact hle y hy
    have hnlt : n < Q * U * (y + 1) := by
      have := hoy y hy
      rw [← hQ] at this
      have hQU : 0 < Q * U := by
        rcases Nat.eq_zero_or_pos (Q * U) with h | h
        · exfalso
          have : P * U = 0 := by rw [← hyQ, mul_assoc, h, mul_zero]
          omega
        · exact h
      omega
    have cyQ : Nat.Coprime y Q := by
      rw [hQ]
      refine Nat.Coprime.prod_right (fun z hz => ?_)
      exact (Nat.coprime_primes hyp (hRp z (Finset.mem_of_mem_erase hz))).2
        (Ne.symm (Finset.ne_of_mem_erase hz))
    have cKQ : Nat.Coprime K Q := Nat.Coprime.coprime_dvd_right ⟨y, by rw [← hyQ]; ring⟩ cKP
    have cVQ : Nat.Coprime V Q := Nat.Coprime.coprime_dvd_right ⟨y, by rw [← hyQ]; ring⟩ cVP
    have cVy : Nat.Coprime V y := (hRV y hy).symm
    have hsVy : sigma 1 (V * y) = sigma 1 V * (y + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cVy, sigma_p hyp]
    have hQU : Q * U ∣ sigma 1 (K ^ 2) * sigma 1 V := by
      refine dvd_trans ?_ hDd
      exact ⟨y, by rw [← hyQ]; ring⟩
    have e : E * Q * K * (V * y) = n := by rw [hn, ← hyQ]; ring
    have := merge_KE_core (E := E * Q) (K := K) (V := V * y) (D := Q * U * (y + 1))
      (Nat.Coprime.mul_right hKV (hRK y hy).symm)
      (Nat.Coprime.mul_right hKE cKQ)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right hVE cVQ)
        (Nat.Coprime.mul_right (hRE y hy) cyQ))
      (by rw [e]; exact hnlt)
      (by
        rw [hsVy, ← mul_assoc]
        exact Nat.mul_dvd_mul_right hQU _)
      ((hKU.mul_left Q).mul_right _)
      (by rw [e]; exact hwK (Q * U * (y + 1)) ((dvd_mul_left U Q).mul_right _) hnD hgoodX)
      (by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.Coprime.mul_left (Nat.Coprime.mul_left cVQ.symm hUV) (hR1V y hy)
        · refine (cop hyp ?_).symm
          refine ndvd_mul hyp (ndvd_mul hyp ?_ (hRU y hy)) (not_dvd_succ_self hyp.two_le)
          exact (hyp.coprime_iff_not_dvd).1 cyQ)
    rwa [e] at this

end A248008

#print axioms A248008.switch_merge
