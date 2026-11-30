import PQRCore

/-!
# A248008: switching theorem with divisor options

`n = E · R̄ · K · V`, `D₀ · L = R̄ · U ∣ σ(K²) σ(V)`.  Options for `m + n`:

* `D₀ · h` for `h ∈ H` (divisors of `L`), every `y ∈ R` in the free cofactor;
* `D₀ L (y + 1) / y` for `y ∈ R` (`y` moved to `V` and divided out).

A critical prime `x ∣ K` kills at most one option provided `x ∤ h' - h`, `x ∤ y' - y` and
`x ∤ L (y + 1) - h y`.  So `|X| < |H| + |R|` critical primes are allowed: the number of options
grows with the number of prime factors of `n`.  (`R = ∅` is the unified merge theorem for
squarefree `K`; `H = {L}` is `switch_merge`.)
-/

open ArithmeticFunction

namespace A248008

/-- Pigeonhole over an indexed family of values of `m + n`. -/
lemma pigeon_idx {ι : Type*} [DecidableEq ι] {n : ℕ} (X : Finset ℕ) (O : Finset ι) (val : ι → ℕ)
    (hc : X.card < O.card)
    (hex : ∀ x ∈ X, ∀ i ∈ O, ∀ j ∈ O, i ≠ j → x ^ 2 ∣ val i - n → x ^ 2 ∣ val j - n → False) :
    ∃ i ∈ O, ∀ x ∈ X, ¬ x ^ 2 ∣ val i - n := by
  by_contra hno
  have hall : ∀ i ∈ O, ∃ x, x ∈ X ∧ x ^ 2 ∣ val i - n := by
    intro i hi
    by_contra hcon
    exact hno ⟨i, hi, fun x hx hbad => hcon ⟨x, hx, hbad⟩⟩
  choose! f hf using hall
  have hcard : O.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
    intro i hi j hj hEq
    have h1 := hf i (Finset.mem_coe.1 hi)
    have h2 := hf j (Finset.mem_coe.1 hj)
    by_contra hne
    exact hex (f i) h1.1 i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) hne h1.2 (hEq ▸ h2.2)
  omega

open PQR in
set_option maxHeartbeats 4000000 in
theorem switch_merge_H {E K V U D0 L : ℕ} (X R H : Finset ℕ)
    (hRp : ∀ y ∈ R, y.Prime) (hXp : ∀ x ∈ X, x.Prime) (hcard : X.card < H.card + R.card)
    (hL : 0 < L) (hHL : ∀ h ∈ H, h ∣ L) (hHpos : ∀ h ∈ H, 0 < h)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hRK : ∀ y ∈ R, Nat.Coprime y K) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hRE : ∀ y ∈ R, Nat.Coprime y E) (hR1V : ∀ y ∈ R, Nat.Coprime (y + 1) V)
    (hRU : ∀ y ∈ R, ¬ y ∣ U)
    (hD0 : D0 * L = (∏ y ∈ R, y) * U)
    (hDd : D0 * L ∣ sigma 1 (K ^ 2) * sigma 1 V)
    (hKD : K ∣ D0) (hDV : Nat.Coprime (D0 * L) V)
    (hlt : E * (∏ y ∈ R, y) * K * V < D0)
    (hprimes : ∀ x : ℕ, x.Prime → x ∣ K → x ∈ X ∨ x ^ 2 ∣ D0)
    (hsq : ∀ x : ℕ, x.Prime → x ∣ K → ¬ x ^ 2 ∣ E * (∏ y ∈ R, y) * K * V)
    (hXK : ∀ x ∈ X, x ∣ K)
    (hXH : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → ¬ x ∣ h' - h)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' → ¬ x ∣ y' - y)
    (hXHR : ∀ x ∈ X, ∀ h ∈ H, ∀ y ∈ R, ¬ x ∣ L * (y + 1) - h * y) :
    ∃ m : ℕ, 0 < m ∧
      m + E * (∏ y ∈ R, y) * K * V ∣ sigma 1 (m * (E * (∏ y ∈ R, y) * K * V)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hP] at hD0 hlt hsq ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = E * P * K * V := ⟨_, rfl⟩
  rw [← hn] at hlt hsq ⊢
  have hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ n := fun x hx => hsq x (hXp x hx) (hXK x hx)
  have hPy : ∀ y ∈ R, y * ∏ z ∈ R.erase y, z = P := fun y hy => by
    rw [hP]; exact Finset.mul_prod_erase R (fun z => z) hy
  have hhL : ∀ h ∈ H, h ≤ L := fun h hh => Nat.le_of_dvd hL (hHL h hh)
  have hnh : ∀ h ∈ H, n < D0 * h := fun h hh =>
    lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right D0 (hHpos h hh))
  have hD0L : D0 ≤ D0 * L := Nat.le_mul_of_pos_right D0 hL
  have hoyL : ∀ y ∈ R, y * ((∏ z ∈ R.erase y, z) * U * (y + 1)) = D0 * L * (y + 1) :=
    fun y hy => by
      rw [hD0, ← hPy y hy]; ring
  have hoy : ∀ y ∈ R, (∏ z ∈ R.erase y, z) * U * (y + 1) = D0 * L + (∏ z ∈ R.erase y, z) * U :=
    fun y hy => by rw [hD0, ← hPy y hy]; ring
  have hDy : ∀ y ∈ R, D0 * L ≤ (∏ z ∈ R.erase y, z) * U * (y + 1) := fun y hy => by
    rw [hoy y hy]; omega
  have hny : ∀ y ∈ R, n < (∏ z ∈ R.erase y, z) * U * (y + 1) := fun y hy =>
    lt_of_lt_of_le hlt (le_trans hD0L (hDy y hy))
  -- two divisor options
  have exH : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → x ^ 2 ∣ D0 * h - n → x ^ 2 ∣ D0 * h' - n →
      False := by
    intro x hx h hh h' hh' hlt' h1 h2
    have hT : D0 * h' = D0 * h + (h' - h) * D0 := by
      rw [mul_comm (h' - h) D0, ← Nat.mul_add]; congr 1; omega
    have h3 := excl hT (hnh h hh).le h1 h2
    have h4 : x ^ 2 ∣ D0 := sq_dvd_of_mul (hXp x hx) (hXH x hx h hh h' hh' hlt') h3
    exact sat (h4.mul_right h) (hXn x hx) (hnh h hh).le h1
  -- a divisor option against a switched option
  have exHR : ∀ x ∈ X, ∀ h ∈ H, ∀ y ∈ R, x ^ 2 ∣ D0 * h - n →
      x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * (y + 1) - n → False := by
    intro x hx h hh y hy h1 h2
    have hle1 : D0 * h ≤ (∏ z ∈ R.erase y, z) * U * (y + 1) :=
      le_trans (Nat.mul_le_mul_left D0 (hhL h hh)) (hDy y hy)
    obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le hle1
    have h3 := excl hT (hnh h hh).le h1 h2
    have hle2 : h * y ≤ L * (y + 1) :=
      le_trans (Nat.mul_le_mul_right y (hhL h hh)) (Nat.mul_le_mul_left L (Nat.le_succ y))
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle2
    have hc' : L * (y + 1) - h * y = c := by omega
    have hyT : y * T = c * D0 := by
      have e1 := hoyL y hy
      rw [hT, Nat.mul_add] at e1
      have e2 : D0 * L * (y + 1) = D0 * (h * y) + D0 * c := by
        rw [mul_assoc, hc, Nat.mul_add]
      have e3 : y * (D0 * h) = D0 * (h * y) := by ring
      have e4 : c * D0 = D0 * c := mul_comm _ _
      omega
    have h4 : x ^ 2 ∣ c * D0 := by rw [← hyT]; exact h3.mul_left y
    have hxc : ¬ x ∣ c := by rw [← hc']; exact hXHR x hx h hh y hy
    have h5 : x ^ 2 ∣ D0 := sq_dvd_of_mul (hXp x hx) hxc h4
    exact sat (h5.mul_right h) (hXn x hx) (hnh h hh).le h1
  -- two switched options
  have exR : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' →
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
    have hle2 : n ≤ (∏ z ∈ R.erase y', z) * U * (y' + 1) := (hny y' hy').le
    rw [e1] at h1
    rw [e2] at h2 hle2
    obtain ⟨d, rfl⟩ : ∃ d, y' = y + d := ⟨y' - y, by omega⟩
    have hT : (y + d) * P2 * U * (y + 1) = y * P2 * U * (y + d + 1) + d * (P2 * U) := by ring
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
  have hUdvd : U ∣ D0 * L := ⟨P, by rw [hD0]; ring⟩
  have hUV : Nat.Coprime U V := Nat.Coprime.coprime_dvd_left hUdvd hDV
  have hKU : K ∣ U := by
    have : K ∣ P * U := by rw [← hD0]; exact hKD.mul_right L
    exact cKP.dvd_of_dvd_mul_left this
  have hwK : ∀ D : ℕ, (∀ p : ℕ, p.Prime → p ∣ K → p ^ 2 ∣ D0 → p ^ 2 ∣ D) → n ≤ D →
      (∀ x ∈ X, ¬ x ^ 2 ∣ D - n) → ∀ w, D - n = K * w → Nat.Coprime w K := by
    intro D hsatD hnD hgood w hw
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    have hkill : p ^ 2 ∣ D - n := by
      rw [hw, pow_two]; exact Nat.mul_dvd_mul hpK hpw
    rcases hprimes p hp hpK with hpX | hpU
    · exact hgood p hpX hkill
    · exact sat (hsatD p hp hpK hpU) (hsq p hp hpK) hnD hkill
  -- pigeonhole over `H ⊔ R`
  obtain ⟨i, hi, hgood⟩ := pigeon_idx (n := n) X (H.disjSum R)
    (Sum.elim (fun h => D0 * h) (fun y => (∏ z ∈ R.erase y, z) * U * (y + 1)))
    (by rw [Finset.card_disjSum]; exact hcard)
    (by
      intro x hx i hi j hj hne h1 h2
      rcases i with h | y <;> rcases j with h' | y'
      · have hh := Finset.inl_mem_disjSum.1 hi
        have hh' := Finset.inl_mem_disjSum.1 hj
        simp only [Sum.elim_inl] at h1 h2
        have hne' : h ≠ h' := fun e => hne (by rw [e])
        rcases Nat.lt_or_gt_of_ne hne' with hl | hl
        · exact exH x hx h hh h' hh' hl h1 h2
        · exact exH x hx h' hh' h hh hl h2 h1
      · simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
        exact exHR x hx h (Finset.inl_mem_disjSum.1 hi) y' (Finset.inr_mem_disjSum.1 hj) h1 h2
      · simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
        exact exHR x hx h' (Finset.inl_mem_disjSum.1 hj) y (Finset.inr_mem_disjSum.1 hi) h2 h1
      · have hy := Finset.inr_mem_disjSum.1 hi
        have hy' := Finset.inr_mem_disjSum.1 hj
        simp only [Sum.elim_inr] at h1 h2
        have hne' : y ≠ y' := fun e => hne (by rw [e])
        rcases Nat.lt_or_gt_of_ne hne' with hl | hl
        · exact exR x hx y hy y' hy' hl h1 h2
        · exact exR x hx y' hy' y hy hl h2 h1)
  rcases i with h | y
  · -- a divisor option
    have hh := Finset.inl_mem_disjSum.1 hi
    simp only [Sum.elim_inl] at hgood
    have hdvd : D0 * h ∣ D0 * L := Nat.mul_dvd_mul_left D0 (hHL h hh)
    have := merge_KE_core (E := E * P) (K := K) (V := V) (D := D0 * h) hKV
      (Nat.Coprime.mul_right hKE cKP) (Nat.Coprime.mul_right hVE cVP)
      (by rw [← hn]; exact hnh h hh) (hdvd.trans hDd) (hKD.mul_right h)
      (by
        rw [← hn]
        exact hwK (D0 * h) (fun p _ _ hp2 => hp2.mul_right h) (hnh h hh).le hgood)
      (Nat.Coprime.coprime_dvd_left hdvd hDV)
    rwa [← hn] at this
  · -- a switched option
    have hy := Finset.inr_mem_disjSum.1 hi
    simp only [Sum.elim_inr] at hgood
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ z ∈ R.erase y, z := ⟨_, rfl⟩
    have hyQ : y * Q = P := by rw [hQ]; exact hPy y hy
    have hyp := hRp y hy
    have hnlt : n < Q * U * (y + 1) := by rw [hQ]; exact hny y hy
    have hoyQ : y * (Q * U * (y + 1)) = D0 * L * (y + 1) := by rw [hQ]; exact hoyL y hy
    rw [← hQ] at hgood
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
      exact ⟨y, by rw [hD0, ← hyQ]; ring⟩
    have e : E * Q * K * (V * y) = n := by rw [hn, ← hyQ]; ring
    have hsatD : ∀ p : ℕ, p.Prime → p ∣ K → p ^ 2 ∣ D0 → p ^ 2 ∣ Q * U * (y + 1) := by
      intro p hp hpK hp2
      have h1 : p ^ 2 ∣ y * (Q * U * (y + 1)) := by
        rw [hoyQ]; exact (hp2.mul_right L).mul_right _
      have hpy : ¬ p ∣ y := by
        intro hd
        have hpe : p = y := (Nat.prime_dvd_prime_iff_eq hp hyp).1 hd
        have hyK : y ∣ K := hpe ▸ hpK
        have := Nat.dvd_gcd (dvd_refl y) hyK
        rw [hRK y hy] at this
        exact hyp.one_lt.ne' (Nat.dvd_one.1 this)
      exact sq_dvd_of_mul hp hpy h1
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
      (by rw [e]; exact hwK (Q * U * (y + 1)) hsatD hnlt.le hgood)
      (by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.Coprime.mul_left (Nat.Coprime.mul_left cVQ.symm hUV) (hR1V y hy)
        · refine (cop hyp ?_).symm
          refine ndvd_mul hyp (ndvd_mul hyp ?_ (hRU y hy)) (not_dvd_succ_self hyp.two_le)
          exact (hyp.coprime_iff_not_dvd).1 cyQ)
    rwa [e] at this

end A248008

#print axioms A248008.switch_merge_H
