import ClassFree

/-!
# A248008: prime powers in the merged part

`ClassFree` proves `n = E (∏ Q) V` for a set `Q` of merged primes.  Here the merged part may also
contain a block `J` of prime powers: `n = E (∏ Q) J V` with `J p ∣ σ(V)` for every prime `p ∣ J`
(so `p^(a+1) ∣ σ(V)` when `p^a ∥ J`).  The witness `m` is a multiple of `(∏ Q) J` and
`m n = k K V w` with `k = K = (∏ Q') J` (`Q'` the unswitched primes), certified by the unitary
divisor `K² V`.  Main theorem: `class_free_V_pp`.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
/-- `switch_merge_c` for a merged part `K` that need not be squarefree: a prime `p ∣ K` is
saturated if `K p ∣ D₀`; the critical primes `X` divide `n` exactly once. -/
theorem switch_merge_pp {E K V U D0 L c : ℕ} (X R H : Finset ℕ)
    (hRp : ∀ y ∈ R, y.Prime) (hXp : ∀ x ∈ X, x.Prime) (hcard : X.card < H.card + R.card)
    (hL : 0 < L) (hHL : ∀ h ∈ H, h ∣ L) (hHpos : ∀ h ∈ H, 0 < h)
    (hKV : Nat.Coprime K V) (hKE : Nat.Coprime K E) (hVE : Nat.Coprime V E)
    (hRK : ∀ y ∈ R, Nat.Coprime y K) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hRE : ∀ y ∈ R, Nat.Coprime y E) (hcR : ∀ y ∈ R, c ∣ y + 1) (hcV : Nat.Coprime c V)
    (hRU : ∀ y ∈ R, ¬ y ∣ U)
    (hD0 : D0 * L = (∏ y ∈ R, y) * U)
    (hDd : D0 * L ∣ sigma 1 (K ^ 2) * sigma 1 V)
    (hKD : K ∣ D0) (hDV : Nat.Coprime (D0 * L) V)
    (hlt : E * (∏ y ∈ R, y) * K * V < D0)
    (hsz : ∀ y ∈ R, E * (∏ y ∈ R, y) * K * V * y < D0 * L * c)
    (hK0 : 0 < K)
    (hprimes : ∀ x : ℕ, x.Prime → x ∣ K → x ∈ X ∨ K * x ∣ D0)
    (hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ E * (∏ y ∈ R, y) * K * V)
    (hXH : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → ¬ x ∣ h' - h)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' → ¬ x ∣ y' - y)
    (hXHR : ∀ x ∈ X, ∀ h ∈ H, ∀ y ∈ R, ¬ x ∣ (L * c - h * y) + (h * y - L * c)) :
    ∃ m : ℕ, 0 < m ∧
      m + E * (∏ y ∈ R, y) * K * V ∣ sigma 1 (m * (E * (∏ y ∈ R, y) * K * V)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hP] at hD0 hlt hXn hsz ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = E * P * K * V := ⟨_, rfl⟩
  rw [← hn] at hlt hXn hsz ⊢
  have hPy : ∀ y ∈ R, y * ∏ z ∈ R.erase y, z = P := fun y hy => by
    rw [hP]; exact Finset.mul_prod_erase R (fun z => z) hy
  have hhL : ∀ h ∈ H, h ≤ L := fun h hh => Nat.le_of_dvd hL (hHL h hh)
  have hnh : ∀ h ∈ H, n < D0 * h := fun h hh =>
    lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right D0 (hHpos h hh))
  have hD0L : D0 ≤ D0 * L := Nat.le_mul_of_pos_right D0 hL
  have hD0pos : 0 < D0 := by omega
  have hoyL : ∀ y ∈ R, y * ((∏ z ∈ R.erase y, z) * U * c) = D0 * L * c :=
    fun y hy => by
      rw [hD0, ← hPy y hy]; ring
  have hny : ∀ y ∈ R, n < (∏ z ∈ R.erase y, z) * U * c := fun y hy => by
    have h1 := hsz y hy
    rw [← hoyL y hy, mul_comm n y] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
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
      x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * c - n → False := by
    intro x hx h hh y hy h1 h2
    have e1 := hoyL y hy
    have e3 : y * (D0 * h) = D0 * (h * y) := by ring
    have e5 : D0 * L * c = D0 * (L * c) := by ring
    have hxc := hXHR x hx h hh y hy
    rcases Nat.le_total (D0 * h) ((∏ z ∈ R.erase y, z) * U * c) with hle1 | hle1
    · obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le hle1
      have h3 := excl hT (hnh h hh).le h1 h2
      have hle2 : h * y ≤ L * c := by
        have h6 : D0 * (h * y) ≤ D0 * (L * c) := by
          rw [← e3, ← e5, ← e1]; exact Nat.mul_le_mul_left y hle1
        exact Nat.le_of_mul_le_mul_left h6 hD0pos
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle2
      have hyT : y * T = d * D0 := by
        rw [hT, Nat.mul_add] at e1
        have e2 : D0 * (L * c) = D0 * (h * y) + D0 * d := by rw [hd, Nat.mul_add]
        have e4 : d * D0 = D0 * d := mul_comm _ _
        omega
      have h4 : x ^ 2 ∣ d * D0 := by rw [← hyT]; exact h3.mul_left y
      have hxd : ¬ x ∣ d := by
        have hthis : (L * c - h * y) + (h * y - L * c) = d := by omega
        rwa [hthis] at hxc
      have h5 : x ^ 2 ∣ D0 := sq_dvd_of_mul (hXp x hx) hxd h4
      exact sat (h5.mul_right h) (hXn x hx) (hnh h hh).le h1
    · obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le hle1
      have h3 := excl hT (hny y hy).le h2 h1
      have hle2 : L * c ≤ h * y := by
        have h6 : D0 * (L * c) ≤ D0 * (h * y) := by
          rw [← e3, ← e5, ← e1]; exact Nat.mul_le_mul_left y hle1
        exact Nat.le_of_mul_le_mul_left h6 hD0pos
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle2
      have hyT : y * T = d * D0 := by
        have e6 : y * (D0 * h) = y * ((∏ z ∈ R.erase y, z) * U * c) + y * T := by
          rw [hT, Nat.mul_add]
        have e2 : D0 * (h * y) = D0 * (L * c) + D0 * d := by rw [hd, Nat.mul_add]
        have e4 : d * D0 = D0 * d := mul_comm _ _
        omega
      have h4 : x ^ 2 ∣ d * D0 := by rw [← hyT]; exact h3.mul_left y
      have hxd : ¬ x ∣ d := by
        have hthis : (L * c - h * y) + (h * y - L * c) = d := by omega
        rwa [hthis] at hxc
      have h5 : x ^ 2 ∣ D0 := sq_dvd_of_mul (hXp x hx) hxd h4
      exact sat (h5.mul_right h) (hXn x hx) (hnh h hh).le h1
  -- two switched options
  have exR : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' →
      x ^ 2 ∣ (∏ z ∈ R.erase y, z) * U * c - n →
      x ^ 2 ∣ (∏ z ∈ R.erase y', z) * U * c - n → False := by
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
    have hle2 : n ≤ (∏ z ∈ R.erase y', z) * U * c := (hny y' hy').le
    rw [e1] at h1
    rw [e2] at h2 hle2
    obtain ⟨d, rfl⟩ : ∃ d, y' = y + d := ⟨y' - y, by omega⟩
    have hT : (y + d) * P2 * U * c = y * P2 * U * c + d * (P2 * U * c) := by ring
    have h3 := excl hT hle2 h2 h1
    have hxd : ¬ x ∣ d := by
      have := hXR x hx y hy (y + d) hy' hlt'
      rwa [Nat.add_sub_cancel_left] at this
    have h4 : x ^ 2 ∣ P2 * U * c := sq_dvd_of_mul hxp hxd h3
    have h5 : x ^ 2 ∣ y * P2 * U * c := by
      rw [show y * P2 * U * c = y * (P2 * U * c) by ring]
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
  have cKn : Nat.Coprime K (E * P * V) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hKE cKP) hKV
  have hwK : ∀ D : ℕ, (∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ D0 → K * p ∣ D) → n ≤ D →
      (∀ x ∈ X, ¬ x ^ 2 ∣ D - n) → ∀ w, D - n = K * w → Nat.Coprime w K := by
    intro D hsatD hnD hgood w hw
    refine Nat.coprime_of_dvd ?_
    intro p hp hpw hpK
    rcases hprimes p hp hpK with hpX | hpU
    · have hkill : p ^ 2 ∣ D - n := by
        rw [hw, pow_two]; exact Nat.mul_dvd_mul hpK hpw
      exact hgood p hpX hkill
    · have hkill : K * p ∣ D - n := by
        rw [hw]; exact Nat.mul_dvd_mul_left K hpw
      have h1 : K * p ∣ D := hsatD p hp hpK hpU
      have h2 : K * p ∣ D - (D - n) := Nat.dvd_sub h1 hkill
      have e : D - (D - n) = K * (E * P * V) := by
        have e1 : D - (D - n) = n := by omega
        rw [e1, hn]; ring
      rw [e] at h2
      have h3 : p ∣ E * P * V := Nat.dvd_of_mul_dvd_mul_left hK0 h2
      have h4 := Nat.dvd_gcd hpK h3
      rw [cKn] at h4
      exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
  -- pigeonhole over `H ⊔ R`
  obtain ⟨i, hi, hgood⟩ := pigeon_idx (n := n) X (H.disjSum R)
    (Sum.elim (fun h => D0 * h) (fun y => (∏ z ∈ R.erase y, z) * U * c))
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
    have hnlt : n < Q * U * c := by rw [hQ]; exact hny y hy
    have hoyQ : y * (Q * U * c) = D0 * L * c := by rw [hQ]; exact hoyL y hy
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
    have hsatD : ∀ p : ℕ, p.Prime → p ∣ K → K * p ∣ D0 → K * p ∣ Q * U * c := by
      intro p hp hpK hp2
      have h1 : K * p ∣ y * (Q * U * c) := by
        rw [hoyQ]; exact (hp2.mul_right L).mul_right _
      have cyK := hRK y hy
      have cKy : Nat.Coprime (K * p) y :=
        Nat.Coprime.mul_left cyK.symm (Nat.Coprime.coprime_dvd_left hpK cyK.symm)
      exact cKy.dvd_of_dvd_mul_left h1
    have := merge_KE_core (E := E * Q) (K := K) (V := V * y) (D := Q * U * c)
      (Nat.Coprime.mul_right hKV (hRK y hy).symm)
      (Nat.Coprime.mul_right hKE cKQ)
      (Nat.Coprime.mul_left (Nat.Coprime.mul_right hVE cVQ)
        (Nat.Coprime.mul_right (hRE y hy) cyQ))
      (by rw [e]; exact hnlt)
      (by
        rw [hsVy, ← mul_assoc]
        exact Nat.mul_dvd_mul hQU (hcR y hy))
      ((hKU.mul_left Q).mul_right _)
      (by rw [e]; exact hwK (Q * U * c) hsatD hnlt.le hgood)
      (by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact Nat.Coprime.mul_left (Nat.Coprime.mul_left cVQ.symm hUV) hcV
        · refine (cop hyp ?_).symm
          refine ndvd_mul hyp (ndvd_mul hyp ?_ (hRU y hy))
            (fun hd => not_dvd_succ_self hyp.two_le (hd.trans (hcR y hy)))
          exact (hyp.coprime_iff_not_dvd).1 cyQ)
    rwa [e] at this


lemma not_dvd_sigma_sq_prod_J {y J : ℕ} (hy : y.Prime) (W : Finset ℕ)
    (hWp : ∀ x ∈ W, x.Prime) (hWJ : ∀ x ∈ W, Nat.Coprime x J)
    (hyW : ∀ x ∈ W, ¬ y ∣ x ^ 2 + x + 1) (hyJ : ¬ y ∣ sigma 1 (J ^ 2)) :
    ¬ y ∣ sigma 1 (((∏ x ∈ W, x) * J) ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (Nat.Coprime.pow _ _ (Nat.Coprime.prod_left hWJ))]
  exact PQR.ndvd_mul hy (not_dvd_sigma_sq_prod_of hy W hWp hyW) hyJ

/-- Saturation of `K = (∏ W) J`: primes of `W` outside `X` have `x² ∣ u`, and `J p ∣ u` for every
prime `p ∣ J`.  Then `K p ∣ u` for every prime `p ∣ K` outside `X`. -/
lemma sat_prod_J {u J : ℕ} (W X : Finset ℕ) (hWp : ∀ x ∈ W, x.Prime)
    (hWJ : ∀ x ∈ W, Nat.Coprime x J) (hWu : ∀ x ∈ W, x ∣ u)
    (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hJu : J ∣ u)
    (hJsat : ∀ p : ℕ, p.Prime → p ∣ J → J * p ∣ u) :
    ∀ p : ℕ, p.Prime → p ∣ (∏ x ∈ W, x) * J → p ∉ X → (∏ x ∈ W, x) * J * p ∣ u := by
  classical
  intro p hp hpK hpX
  have cWJ : Nat.Coprime (∏ x ∈ W, x) J := Nat.Coprime.prod_left hWJ
  rcases (hp.dvd_mul).1 hpK with h | h
  · obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 h
    have hpb' : p = b := (Nat.prime_dvd_prime_iff_eq hp (hWp b hb)).1 hpb
    have hpW : p ∈ W := by rw [hpb']; exact hb
    have hsplit : ∏ x ∈ W, x = p * ∏ z ∈ W.erase p, z := by
      rw [← Finset.mul_prod_erase W (fun z => z) hpW]
    have hrest : (∏ z ∈ W.erase p, z) ∣ u :=
      Finset.prod_primes_dvd u
        (fun z hz => Nat.prime_iff.1 (hWp z (Finset.mem_of_mem_erase hz)))
        (fun z hz => hWu z (Finset.mem_of_mem_erase hz))
    have hcp : Nat.Coprime (p ^ 2) (∏ z ∈ W.erase p, z) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right (fun z hz => ?_))
      exact (Nat.coprime_primes hp (hWp z (Finset.mem_of_mem_erase hz))).2
        (fun h => Finset.ne_of_mem_erase hz h.symm)
    have h1 : p ^ 2 * ∏ z ∈ W.erase p, z ∣ u :=
      hcp.mul_dvd_of_dvd_of_dvd (hsat p hpW hpX) hrest
    have hcJ : Nat.Coprime (p ^ 2 * ∏ z ∈ W.erase p, z) J :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 (hWJ p hpW))
        (Nat.Coprime.prod_left (fun z hz => hWJ z (Finset.mem_of_mem_erase hz)))
    have e : (∏ x ∈ W, x) * J * p = (p ^ 2 * ∏ z ∈ W.erase p, z) * J := by
      rw [hsplit]; ring
    rw [e]
    exact hcJ.mul_dvd_of_dvd_of_dvd h1 hJu
  · have hWdvd : (∏ x ∈ W, x) ∣ u :=
      Finset.prod_primes_dvd u (fun z hz => Nat.prime_iff.1 (hWp z hz)) hWu
    have hc : Nat.Coprime (∏ x ∈ W, x) (J * p) :=
      Nat.Coprime.mul_right cWJ (Nat.Coprime.coprime_dvd_right h cWJ)
    have e : (∏ x ∈ W, x) * J * p = (∏ x ∈ W, x) * (J * p) := by ring
    rw [e]
    exact hc.mul_dvd_of_dvd_of_dvd hWdvd (hJsat p hp h)

open PQR in
set_option maxHeartbeats 4000000 in
/-- The universal switch with `L = 4`, `c = 2`, divisor options `1, 2, 4`, merged part
`K = (∏ W) J` with `J` any saturated block (prime powers allowed). -/
theorem fclass_univ_pp {E V u J : ℕ} (W X R : Finset ℕ) (hE0 : 0 < E) (hV : 0 < V) (hJ0 : 0 < J)
    (hJV : Nat.Coprime J V) (hJE : Nat.Coprime J E) (hWJ : ∀ x ∈ W, Nat.Coprime x J)
    (hRJ : ∀ y ∈ R, Nat.Coprime y J)
    (hVJ : ∀ p : ℕ, p.Prime → p ∣ V → ¬ p ∣ sigma 1 (J ^ 2))
    (hRJs : ∀ y ∈ R, ¬ y ∣ sigma 1 (J ^ 2))
    (hJu : J ∣ u) (hJsat : ∀ p : ℕ, p.Prime → p ∣ J → J * p ∣ u)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ W, ¬ p ∣ x ^ 2 + x + 1)
    (hRW : ∀ y ∈ R, ∀ x ∈ W, ¬ y ∣ x ^ 2 + x + 1)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hWE : ∀ x ∈ W, Nat.Coprime x E) (hRE : ∀ y ∈ R, Nat.Coprime y E) (hVE : Nat.Coprime V E)
    (h2V : Nat.Coprime 2 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX5 : ∀ x ∈ X, x % 2 = 1 ∧ 5 ≤ x) (hR5 : ∀ y ∈ R, y % 2 = 1 ∧ 5 ≤ y)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 4 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 2)
    (hsize : 4 * (E * ∏ y ∈ R, y) ≤ (∏ x ∈ W, x) * J)
    (hsizeR : ∀ y ∈ R, E * (∏ y ∈ R, y) * y ≤ (∏ x ∈ W, x) * J) :
    ∃ m : ℕ, 0 < m ∧ m + E * (∏ y ∈ R, y) * ((∏ x ∈ W, x) * J) * V ∣
      sigma 1 (m * (E * (∏ y ∈ R, y) * ((∏ x ∈ W, x) * J) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = (∏ x ∈ W, x) * J := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  have cWJ : Nat.Coprime (∏ x ∈ W, x) J := Nat.Coprime.prod_left hWJ
  have hWu' : ∀ x ∈ W, x ∣ u := fun x hx =>
    (Finset.dvd_prod_of_mem (fun z => z) hx).trans hWu
  have hKu : (∏ x ∈ W, x) * J ∣ u := cWJ.mul_dvd_of_dvd_of_dvd hWu hJu
  have hsatK := sat_prod_J W X hWp hWJ hWu' hsat hJu hJsat
  rw [← hK] at hKu hsatK hsize hsizeR ⊢
  have hKpos : 0 < K := by
    rw [hK]; exact Nat.mul_pos (Finset.prod_pos (fun x hx => (hWp x hx).pos)) hJ0
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hxK : ∀ x ∈ W, x ∣ K := fun x hx => by
    rw [hK]; exact (Finset.dvd_prod_of_mem (fun z => z) hx).mul_right J
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.mul_left (Nat.Coprime.prod_left (fun x hx => hWV x hx)) hJV
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod_J hp W hWp hWJ (hVW p hp hpV) (hVJ p hp hpV) hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 4 * (E * P) ≤ K := by rw [hP]; exact hsize
      have hEP : 1 ≤ E * P := Nat.mul_pos hE0 hPpos
      omega
    exact lt_sigma (by nlinarith)
  have cKE : Nat.Coprime K E := by
    rw [hK]; exact Nat.Coprime.mul_left (Nat.Coprime.prod_left (fun x hx => hWE x hx)) hJE
  have hres := switch_merge_pp (E := E) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (4 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 4) (c := 2) X R ({1, 2, 4} : Finset ℕ) hRp
    (fun x hx => hWp x (hXW hx))
    (by rw [show ({1, 2, 4} : Finset ℕ).card = 3 by decide]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    cKV cKE hVE
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.mul_right (Nat.Coprime.prod_right (fun x hx => ?_)) (hRJ y hy)
      refine (Nat.coprime_primes (hRp y hy) (hWp x hx)).2 ?_
      intro heq
      exact hRu y hy (by rw [heq]; exact (hxK x hx).trans hKu))
    hRV
    hRE
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR5 y hy; omega))
    h2V
    (by
      intro y hy
      have hyp := hRp y hy
      have h5 := hR5 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod_J hyp W hWp hWJ (hRW y hy) (hRJs y hy)
      · intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega)
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hKu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 4 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 4 * (E * P * K * V) ≤ K ^ 2 * V := by
        have : 4 * (E * P) ≤ K := by rw [hP]; exact hsize
        calc 4 * (E * P * K * V) = (4 * (E * P)) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = 4 * (sigma 1 (K ^ 2) * (P * u)) := by
        rw [hu, ← hP]; ring
      rw [e] at h2
      omega)
    (by
      intro y hy
      rw [← hP]
      have hPy : E * P * y ≤ K := by rw [hP]; exact hsizeR y hy
      have h1 : E * P * K * V * y ≤ K ^ 2 * V := by
        calc E * P * K * V * y = (E * P * y) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ hPy
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * (P * u) * 4 * 2 = 2 * (sigma 1 (K ^ 2) * sigma 1 V) := by
        rw [hu, ← hP]; ring
      rw [e]
      omega)
    hKpos
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hsatK p hp hpK hpX) _) _))
    (by
      intro x hxX
      have hx := hXW hxX
      have hxp := hWp x hx
      have hsplit : K = x * ((∏ z ∈ W.erase x, z) * J) := by
        rw [hK, ← Finset.mul_prod_erase W (fun z => z) hx]; ring
      have hxK' : ¬ x ∣ ∏ z ∈ W.erase x, z := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have hbX : b ∈ W := Finset.mem_of_mem_erase hb
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hWp b hbX)).1 hxb
        rw [← this] at hb
        exact (Finset.notMem_erase x W) hb
      have hxP : ¬ x ∣ ∏ y ∈ R, y := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hRp b hb)).1 hxb
        exact hRu b hb (by rw [← this]; exact (hxK x hx).trans hKu)
      have e : E * (∏ y ∈ R, y) * K * V =
          x * (E * (∏ y ∈ R, y) * ((∏ z ∈ W.erase x, z) * J) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp
        (ndvd_mul hxp ((hxp.coprime_iff_not_dvd).1 (hWE x hx)) hxP)
        (ndvd_mul hxp hxK' ((hxp.coprime_iff_not_dvd).1 (hWJ x hx))))
        ((hxp.coprime_iff_not_dvd).1 (hWV x hx))))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx5 := hX5 x hx
      have hle := Nat.le_of_dvd (by omega) hd
      rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
    (by
      intro x hx y hy y' hy' hlt hd
      have := hXR x hx y' hy'
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
    (by
      intro x hx h hh y hy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      have hx5 := hX5 x hx
      have hy5 := hR5 y hy
      have hlt := hXR x hx y hy
      obtain ⟨k, hk⟩ := hd
      have hk3 : k ≤ 3 := by
        by_contra hcon
        have h4 : x * 4 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        rcases hh with rfl | rfl | rfl <;> omega
      rcases hh with rfl | rfl | rfl <;> interval_cases k <;> omega)
  exact hres

open PQR in
set_option maxHeartbeats 2000000 in
/-- `n = E (∏ M) (∏ S) J V` (`J` a saturated block, prime powers allowed): critical primes `M ≠ ∅` (odd, `≥ 5`), saturated primes `S` (any primes,
`2` and `3` included, with `4 x² ∣ σ(V)`), `4 ∣ σ(V)`. -/
theorem fclass_total_pp {E V J : ℕ} (M S : Finset ℕ) (hE0 : 0 < E) (hV : 0 < V) (hJ0 : 0 < J)
    (hJV : Nat.Coprime J V) (hJE : Nat.Coprime J E) (hMJ : ∀ x ∈ M, Nat.Coprime x J)
    (hSJ : ∀ x ∈ S, Nat.Coprime x J)
    (hVJ : ∀ p : ℕ, p.Prime → p ∣ V → ¬ p ∣ sigma 1 (J ^ 2))
    (hMJs : ∀ y ∈ M, ¬ y ∣ sigma 1 (J ^ 2))
    (hJ4 : 4 * J ∣ sigma 1 V) (hJsat4 : ∀ p : ℕ, p.Prime → p ∣ J → 4 * (J * p) ∣ sigma 1 V)
    (hVs : Nat.Coprime V (sigma 1 V)) (h4 : 4 ∣ sigma 1 V) (h2V : Nat.Coprime 2 V)
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1)
    (hMW : ∀ y ∈ M, ∀ x ∈ M ∪ S, ¬ y ∣ x ^ 2 + x + 1)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM5 : ∀ x ∈ M, x % 2 = 1 ∧ 5 ≤ x) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hS4 : ∀ x ∈ S, 4 * x ^ 2 ∣ sigma 1 V)
    (hVE : Nat.Coprime V E) (hME : ∀ x ∈ M, Nat.Coprime x E) (hSE : ∀ x ∈ S, Nat.Coprime x E)
    (hE : (M.card ≤ 2 ∧ 4 * E ≤ (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J)) ∨
      (E ≤ (∏ x ∈ S, x) * J ∧ ∃ x ∈ M, 4 * E ≤ x * ((∏ x ∈ S, x) * J))) :
    ∃ m : ℕ, 0 < m ∧ m + E * (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) * V ∣
      sigma 1 (m * (E * (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) * V)) := by
  classical
  have hWJ' : ∀ x ∈ M ∪ S, Nat.Coprime x J := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hMJ x h
    · exact hSJ x h
  rcases Nat.lt_or_ge M.card 3 with hsmall | hbig
  · -- at most two critical primes: no switch
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ := h4
    have hJu : J ∣ u :=
      Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) (by rw [← hu]; exact hJ4)
    have hJsat : ∀ p : ℕ, p.Prime → p ∣ J → J * p ∣ u := fun p hp hpJ =>
      Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) (by rw [← hu]; exact hJsat4 p hp hpJ)
    have hWp : ∀ x ∈ M ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x h
      · exact hSp x h
    have hWV : ∀ x ∈ M ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x h
      · exact hSV x h
    have hc4 : ∀ x ∈ M, Nat.Coprime x 4 := fun x hx =>
      coprime_four_of_odd (hMp x hx) (hM5 x hx).1
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc4 x hx).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := fun x hx =>
      Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) (by rw [← hu]; exact hS4 x hx)
    have hWu : (∏ x ∈ M ∪ S, x) ∣ u := by
      refine Finset.prod_primes_dvd u (fun x hx => Nat.prime_iff.1 (hWp x hx)) ?_
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMu x h
      · exact dvd_trans (dvd_pow_self x (by norm_num)) (hSu x h)
    have hsat : ∀ x ∈ M ∪ S, x ∉ M → x ^ 2 ∣ u := by
      intro x hx hnx
      rcases Finset.mem_union.1 hx with h | h
      · exact absurd h hnx
      · exact hSu x h
    have hWE : ∀ x ∈ M ∪ S, Nat.Coprime x E := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hME x h
      · exact hSE x h
    have h4E : 4 * E ≤ (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) := by
      rcases hE with ⟨_, h⟩ | ⟨_, x0, hx0M, hx0⟩
      · exact h
      · have h1 : x0 ∣ ∏ x ∈ M, x := Finset.dvd_prod_of_mem (fun z => z) hx0M
        have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hMp x hx).pos)) h1
        exact le_trans hx0 (Nat.mul_le_mul_right _ h2)
    have hsize : 4 * (E * ∏ y ∈ (∅ : Finset ℕ), y) ≤ (∏ x ∈ M ∪ S, x) * J := by
      rw [Finset.prod_empty, hW]
      calc 4 * (E * 1) = 4 * E := by ring
        _ ≤ (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) := h4E
        _ = (∏ x ∈ M, x) * (∏ x ∈ S, x) * J := by ring
    have hres := fclass_univ_pp (E := E) (V := V) (u := u) (J := J) (M ∪ S) M (∅ : Finset ℕ)
      hE0 hV hJ0 hJV hJE hWJ' (fun y hy => absurd hy (Finset.notMem_empty y)) hVJ
      (fun y hy => absurd hy (Finset.notMem_empty y)) hJu hJsat hVs hVW
      (fun y hy => absurd hy (Finset.notMem_empty y))
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y))
      hWE (fun y hy => absurd hy (Finset.notMem_empty y)) hVE h2V
      hWp (fun y hy => absurd hy (Finset.notMem_empty y))
      hM5 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega) hsize
      (fun y hy => absurd hy (Finset.notMem_empty y))
    have e : E * (∏ y ∈ (∅ : Finset ℕ), y) * ((∏ x ∈ M ∪ S, x) * J) * V =
        E * (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) * V := by
      rw [Finset.prod_empty, hW]; ring
    rwa [e] at hres
  · -- three or more critical primes: the universal switch
    obtain ⟨hE1, x0, hx0M, hx0⟩ :
        E ≤ (∏ x ∈ S, x) * J ∧ ∃ x ∈ M, 4 * E ≤ x * ((∏ x ∈ S, x) * J) := by
      rcases hE with ⟨hc, _⟩ | h
      · omega
      · exact h
    have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨xs, hxs⟩ : ∃ xs, xs = M.max' hMne := ⟨_, rfl⟩
    have hxsM : xs ∈ M := by rw [hxs]; exact Finset.max'_mem M hMne
    obtain ⟨X', R, hU, hD, hO, hC⟩ := split_half (M.erase xs).card (M.erase xs) rfl
    have hX'M : ∀ x ∈ X', x ∈ M.erase xs := fun x hx => by
      rw [← hU]; exact Finset.mem_union_left _ hx
    have hRE : ∀ y ∈ R, y ∈ M.erase xs := fun y hy => by
      rw [← hU]; exact Finset.mem_union_right _ hy
    have hEM : ∀ x ∈ M.erase xs, x ∈ M ∧ x < xs := by
      intro x hx
      have h1 := Finset.mem_of_mem_erase hx
      have h2 := Finset.ne_of_mem_erase hx
      have h3 : x ≤ xs := by rw [hxs]; exact Finset.le_max' M x h1
      exact ⟨h1, by omega⟩
    have hRM : ∀ y ∈ R, y ∈ M := fun y hy => (hEM y (hRE y hy)).1
    have hxsX' : xs ∉ X' := fun h => Finset.notMem_erase xs M (hX'M xs h)
    obtain ⟨X, hXdef⟩ : ∃ X, X = insert xs X' := ⟨_, rfl⟩
    have memX : ∀ x, x ∈ X ↔ x = xs ∨ x ∈ X' := fun x => by rw [hXdef, Finset.mem_insert]
    have hXM : ∀ x ∈ X, x ∈ M := by
      intro x hx
      rcases (memX x).1 hx with h | h
      · rw [h]; exact hxsM
      · exact (hEM x (hX'M x h)).1
    have hXprod : ∏ x ∈ X, x = xs * ∏ x ∈ X', x := by
      rw [hXdef]; exact Finset.prod_insert hxsX'
    have hEprod : ∏ x ∈ M.erase xs, x = (∏ x ∈ X', x) * ∏ y ∈ R, y := by
      rw [← hU]; exact Finset.prod_union hD
    have hprod : ∏ x ∈ M, x = (∏ x ∈ X, x) * ∏ y ∈ R, y := by
      rw [← Finset.mul_prod_erase M (fun z => z) hxsM, hEprod, hXprod]; ring
    have hOX : ∀ x ∈ X, ∀ y ∈ R, y < x := by
      intro x hx y hy
      rcases (memX x).1 hx with h | h
      · rw [h]; exact (hEM y (hRE y hy)).2
      · exact hO x h y hy
    have hXcard : X.card ≤ R.card + 2 := by
      rw [hXdef, Finset.card_insert_of_notMem hxsX']
      omega
    have hXS : Disjoint X S := Finset.disjoint_of_subset_left (fun x hx => hXM x hx) hMS
    have hRS : ∀ y ∈ R, y ∉ S := fun y hy hyS => Finset.disjoint_left.1 hMS (hRM y hy) hyS
    have hWX : ∏ x ∈ X ∪ S, x = (∏ x ∈ X, x) * ∏ x ∈ S, x := Finset.prod_union hXS
    have hRdvd : (∏ y ∈ R, y) ∣ sigma 1 V :=
      Finset.prod_primes_dvd (sigma 1 V) (fun y hy => Nat.prime_iff.1 (hMp y (hRM y hy)))
        (fun y hy => hM1 y (hRM y hy))
    have hR4c : Nat.Coprime 4 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy =>
        (coprime_four_of_odd (hMp y (hRM y hy)) (hM5 y (hRM y hy)).1).symm)
    obtain ⟨u, hu⟩ : 4 * (∏ y ∈ R, y) ∣ sigma 1 V := hR4c.mul_dvd_of_dvd_of_dvd h4 hRdvd
    have hu' : sigma 1 V = 4 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hJR : Nat.Coprime J (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hMJ y (hRM y hy)).symm)
    have hJsat : ∀ p : ℕ, p.Prime → p ∣ J → J * p ∣ u := by
      intro p hp hpJ
      have h1 : 4 * (J * p) ∣ 4 * ((∏ y ∈ R, y) * u) := by rw [← hu']; exact hJsat4 p hp hpJ
      have h2 : J * p ∣ (∏ y ∈ R, y) * u := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
      have hc : Nat.Coprime (J * p) (∏ y ∈ R, y) :=
        Nat.Coprime.mul_left hJR (Nat.Coprime.coprime_dvd_left hpJ hJR)
      exact hc.dvd_of_dvd_mul_left h2
    have hJu : J ∣ u := by
      have h1 : 4 * J ∣ 4 * ((∏ y ∈ R, y) * u) := by rw [← hu']; exact hJ4
      have h2 : J ∣ (∏ y ∈ R, y) * u := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
      exact hJR.dvd_of_dvd_mul_left h2
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨4 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 2 = 1 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (4 * ∏ y ∈ R, y) := by
      intro x hx hx2 hxR
      exact Nat.Coprime.mul_right (coprime_four_of_odd hx hx2)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM5 x (hXM x hx)).1
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 4 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hc : Nat.Coprime x (∏ y ∈ R, y) :=
        Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes (hSp x hx) (hMp y (hRM y hy))).2
            (fun heq => hRS y hy (by rw [← heq]; exact hx)))
      have h1 : 4 * x ^ 2 ∣ 4 * ((∏ y ∈ R, y) * u) := by rw [← hu']; exact hS4 x hx
      have h2 : x ^ 2 ∣ (∏ y ∈ R, y) * u := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
      exact (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left h2
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
    have hWsub : ∀ x ∈ X ∪ S, x ∈ M ∪ S := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ (hXM x h)
      · exact Finset.mem_union_right _ h
    have hWu : (∏ x ∈ X ∪ S, x) ∣ u := by
      refine Finset.prod_primes_dvd u (fun x hx => Nat.prime_iff.1 (hWp x hx)) ?_
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hXu x h
      · exact dvd_trans (dvd_pow_self x (by norm_num)) (hSu x h)
    have hsat : ∀ x ∈ X ∪ S, x ∉ X → x ^ 2 ∣ u := by
      intro x hx hnx
      rcases Finset.mem_union.1 hx with h | h
      · exact absurd h hnx
      · exact hSu x h
    have hWV : ∀ x ∈ X ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x (hXM x h)
      · exact hSV x h
    have hXle : ∏ x ∈ X, x ≤ ∏ x ∈ X ∪ S, x := by
      rw [hWX]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun x hx => (hSp x hx).pos))
    have hbounds := prod_lower_le (X := X') (R := R) hO
      (fun x hx => (hMp x (hEM x (hX'M x hx)).1).two_le) (fun y hy => (hMp y (hRM y hy)).pos)
    have hRX' : ∏ y ∈ R, y ≤ ∏ x ∈ X', x := hbounds.1 (by omega)
    have hWE : ∀ x ∈ X ∪ S, Nat.Coprime x E := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hME x (hXM x h)
      · exact hSE x h
    have hx0le : x0 ≤ xs := by rw [hxs]; exact Finset.le_max' M x0 hx0M
    have h4E : 4 * E ≤ xs * ((∏ x ∈ S, x) * J) := le_trans hx0 (Nat.mul_le_mul_right _ hx0le)
    have hsize : 4 * (E * ∏ y ∈ R, y) ≤ (∏ x ∈ X ∪ S, x) * J := by
      rw [hWX, hXprod]
      calc 4 * (E * ∏ y ∈ R, y) = (4 * E) * ∏ y ∈ R, y := by ring
        _ ≤ (xs * ((∏ x ∈ S, x) * J)) * ∏ x ∈ X', x := Nat.mul_le_mul h4E hRX'
        _ = xs * (∏ x ∈ X', x) * (∏ x ∈ S, x) * J := by ring
    have hsizeR : ∀ y ∈ R, E * (∏ y ∈ R, y) * y ≤ (∏ x ∈ X ∪ S, x) * J := by
      intro y hy
      rw [hWX, hXprod]
      have hylt := (hEM y (hRE y hy)).2
      calc E * (∏ y ∈ R, y) * y = E * ((∏ y ∈ R, y) * y) := by ring
        _ ≤ ((∏ x ∈ S, x) * J) * ((∏ x ∈ X', x) * xs) :=
            Nat.mul_le_mul hE1 (Nat.mul_le_mul hRX' (le_of_lt hylt))
        _ = xs * (∏ x ∈ X', x) * (∏ x ∈ S, x) * J := by ring
    have e : E * (∏ y ∈ R, y) * ((∏ x ∈ X ∪ S, x) * J) * V =
        E * (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) * V := by
      rw [hWX, hprod]; ring
    have := fclass_univ_pp (E := E) (V := V) (u := u) (J := J) (X ∪ S) X R hE0 hV hJ0
      hJV hJE (fun x hx => hWJ' x (hWsub x hx)) (fun y hy => hMJ y (hRM y hy)) hVJ
      (fun y hy => hMJs y (hRM y hy)) hJu hJsat hVs
      (fun p hp hpV x hx => hVW p hp hpV x (hWsub x hx))
      (fun y hy x hx => hMW y (hRM y hy) x (hWsub x hx))
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy))
      hWE (fun y hy => hME y (hRM y hy)) hVE h2V
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM5 x (hXM x hx)) (fun y hy => hM5 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- **General form with prime powers in the merged part.**  `n = E (∏ Q) J V`, pairwise coprime:
`V > 1` with `gcd(V, σ(V)) = 1` (unmerged), `Q` a set of primes dividing `σ(V)` (merged, each
dividing `n` once), `J` a *saturated block*: any number (prime powers allowed) with
`J p ∣ σ(V)` for every prime `p ∣ J`, i.e. `p^(a+1) ∣ σ(V)` when `p^a ∥ J`; `E ≥ 1` free.
The witness has `m ≡ 0 (mod (∏ Q) J)`, so `m n` contains `p^(2a)` for `p^a ∥ J`.  Assume
* `2` and `3`, if in `Q`, are saturated (`x² ∣ σ(V)`);
* if `Q` has a critical prime (`x² ∤ σ(V)`): `V` odd, `4 ∣ σ(V)`, `16 ∣ σ(V)` when `2 ∈ Q`,
  and `4 J p ∣ σ(V)` for every prime `p ∣ J`;
* no prime of `V` and no critical prime divides `σ(J²)` or `x² + x + 1` for another `x ∈ Q`;
* size, with `Π = (product of the saturated primes of Q) · J`: either `E ≤ Π`, and if there is
  a critical prime, `4 E ≤ x Π` for some critical `x`; or there are one or two critical primes
  and `4 E ≤ (their product) Π`.
Then `n` has a witness.  `J = 1` is `class_free_V`. -/
theorem class_free_V_pp (E V J : ℕ) (Q : Finset ℕ) (hE0 : 0 < E) (hV1 : 1 < V) (hJ0 : 0 < J)
    (hJV : Nat.Coprime J V) (hJE : Nat.Coprime J E) (hQJ : ∀ x ∈ Q, Nat.Coprime x J)
    (hJσ : J ∣ sigma 1 V) (hJsat : ∀ p : ℕ, p.Prime → p ∣ J → J * p ∣ sigma 1 V)
    (hstarVJ : ∀ p : ℕ, p.Prime → p ∣ V → ¬ p ∣ sigma 1 (J ^ 2))
    (hstarQJ : ∀ y ∈ Q, ¬ y ^ 2 ∣ sigma 1 V → ¬ y ∣ sigma 1 (J ^ 2))
    (hVs : Nat.Coprime V (sigma 1 V)) (hVE : Nat.Coprime V E)
    (hQp : ∀ x ∈ Q, x.Prime) (hQV : ∀ x ∈ Q, Nat.Coprime x V) (hQE : ∀ x ∈ Q, Nat.Coprime x E)
    (hQσ : ∀ x ∈ Q, x ∣ sigma 1 V)
    (hsmall : ∀ x ∈ Q, x < 5 → x ^ 2 ∣ sigma 1 V)
    (hcrit : (∃ x ∈ Q, ¬ x ^ 2 ∣ sigma 1 V) →
      Nat.Coprime 2 V ∧ 4 ∣ sigma 1 V ∧ (2 ∈ Q → 16 ∣ sigma 1 V) ∧ 4 * J ∣ sigma 1 V ∧
        ∀ p : ℕ, p.Prime → p ∣ J → 4 * (J * p) ∣ sigma 1 V)
    (hstarV : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ Q, ¬ p ∣ x ^ 2 + x + 1)
    (hstarQ : ∀ y ∈ Q, ¬ y ^ 2 ∣ sigma 1 V → ∀ x ∈ Q, y ≠ x → ¬ y ∣ x ^ 2 + x + 1)
    (hE : (E ≤ ((∏ x ∈ Q.filter (fun x => x ^ 2 ∣ sigma 1 V), x) * J) ∧
        ((∃ x ∈ Q, ¬ x ^ 2 ∣ sigma 1 V) → ∃ x ∈ Q, ¬ x ^ 2 ∣ sigma 1 V ∧
          4 * E ≤ x * ((∏ x ∈ Q.filter (fun x => x ^ 2 ∣ sigma 1 V), x) * J))) ∨
      ((∃ x ∈ Q, ¬ x ^ 2 ∣ sigma 1 V) ∧
        (Q.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V)).card ≤ 2 ∧
        4 * E ≤ (∏ x ∈ Q.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V), x) *
          ((∏ x ∈ Q.filter (fun x => x ^ 2 ∣ sigma 1 V), x) * J))) :
    ∃ m : ℕ, 0 < m ∧ m + E * ((∏ x ∈ Q, x) * J) * V ∣
      sigma 1 (m * (E * ((∏ x ∈ Q, x) * J) * V)) := by
  classical
  have hV : 0 < V := by omega
  have hself : ∀ q ∈ Q, ¬ q ∣ q ^ 2 + q + 1 := by
    intro q hq hd
    rw [show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring] at hd
    have h1 := (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 hd
    exact (hQp q hq).one_lt.ne' (Nat.dvd_one.1 h1)
  obtain ⟨S, hS⟩ : ∃ S, S = Q.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Q.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  rw [← hS, ← hM] at hE
  have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ Q, x := by
    rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not Q _ _
  have memS : ∀ x, x ∈ S ↔ x ∈ Q ∧ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hS, Finset.mem_filter]
  have memM : ∀ x, x ∈ M ↔ x ∈ Q ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hM, Finset.mem_filter]
  have hMQ : ∀ x ∈ M, x ∈ Q := fun x hx => ((memM x).1 hx).1
  have hSQ : ∀ x ∈ S, x ∈ Q := fun x hx => ((memS x).1 hx).1
  have hSp : ∀ x ∈ S, x.Prime := fun x hx => hQp x (hSQ x hx)
  have hWQ : ∀ x ∈ M ∪ S, x ∈ Q := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hMQ x h
    · exact hSQ x h
  have hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1 :=
    fun p hp hpV x hx => hstarV p hp hpV x (hWQ x hx)
  have hMW : ∀ y ∈ M, ∀ x ∈ M ∪ S, ¬ y ∣ x ^ 2 + x + 1 := by
    intro y hy x hx hd
    by_cases hyx : y = x
    · rw [hyx] at hd
      exact hself x (hWQ x hx) hd
    · exact hstarQ y (hMQ y hy) ((memM y).1 hy).2 x (hWQ x hx) hyx hd
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · -- every merged prime is saturated: `m = σ(K²) σ(V) - n`
    have hE1 : E ≤ (∏ x ∈ S, x) * J := by
      rcases hE with ⟨h, _⟩ | ⟨⟨x, hxQ, hxc⟩, _⟩
      · exact h
      · have hxM : x ∈ M := (memM x).2 ⟨hxQ, hxc⟩
        rw [hM0] at hxM
        exact absurd hxM (Finset.notMem_empty x)
    obtain ⟨K, hK⟩ : ∃ K, K = (∏ x ∈ S, x) * J := ⟨_, rfl⟩
    rw [← hK] at hE1
    have hSJ : ∀ x ∈ S, Nat.Coprime x J := fun x hx => hQJ x (hSQ x hx)
    have hKpos : 0 < K := by
      rw [hK]; exact Nat.mul_pos (Finset.prod_pos (fun x hx => (hSp x hx).pos)) hJ0
    have cKV : Nat.Coprime K V := by
      rw [hK]
      exact Nat.Coprime.mul_left (Nat.Coprime.prod_left (fun x hx => hQV x (hSQ x hx))) hJV
    have cKE : Nat.Coprime K E := by
      rw [hK]
      exact Nat.Coprime.mul_left (Nat.Coprime.prod_left (fun x hx => hQE x (hSQ x hx))) hJE
    have hKσ : K ∣ sigma 1 V := by
      rw [hK]
      exact (Nat.Coprime.prod_left hSJ).mul_dvd_of_dvd_of_dvd
        (Finset.prod_primes_dvd (sigma 1 V) (fun z hz => Nat.prime_iff.1 (hSp z hz))
          (fun z hz => hQσ z (hSQ z hz))) hJσ
    have hsatK := sat_prod_J (u := sigma 1 V) S (∅ : Finset ℕ) hSp hSJ
      (fun z hz => hQσ z (hSQ z hz)) (fun x hx _ => ((memS x).1 hx).2) hJσ hJsat
    rw [← hK] at hsatK
    have cVD : Nat.Coprime V (sigma 1 (K ^ 2) * sigma 1 V) := by
      refine Nat.Coprime.mul_right ?_ hVs
      refine Nat.coprime_of_dvd ?_
      intro p hp hpV hps
      rw [hK] at hps
      exact not_dvd_sigma_sq_prod_J hp S hSp hSJ
        (fun x hx => hVW p hp hpV x (Finset.mem_union_right _ hx)) (hstarVJ p hp hpV) hps
    have hK2pos : 0 < K ^ 2 := pow_pos hKpos 2
    have hsz : E * K * V < sigma 1 (K ^ 2) * sigma 1 V := by
      have a : E * K * V ≤ K ^ 2 * V := by
        calc E * K * V ≤ K * K * V := Nat.mul_le_mul_right V (Nat.mul_le_mul_right K hE1)
          _ = K ^ 2 * V := by ring
      have b : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        PQR.mul_lt' (self_le_sigma hK2pos) (lt_sigma hV1)
          (lt_of_lt_of_le hK2pos (self_le_sigma hK2pos))
      omega
    have hres := master_merge_E (E := E) (K := K) (V := V)
      (D0 := sigma 1 (K ^ 2) * sigma 1 V) (∅ : Finset ℕ) 0 (by simp) hKpos cKV cKE hVE
      (fun x hx => absurd hx (Finset.notMem_empty x))
      (fun x hx => absurd hx (Finset.notMem_empty x))
      (fun x hx => absurd hx (Finset.notMem_empty x))
      (by rw [pow_zero, mul_one])
      (dvd_mul_of_dvd_right hKσ _)
      (by
        intro p hp hpK
        right
        exact dvd_mul_of_dvd_right (hsatK p hp hpK (Finset.notMem_empty p)) _)
      (by rw [pow_zero, mul_one]; exact cVD.symm)
      hsz
    have e : E * K * V = E * ((∏ x ∈ Q, x) * J) * V := by
      rw [← hSM, hM0, Finset.prod_empty, mul_one, ← hK]
    rwa [e] at hres
  · -- at least one critical prime
    have hcr : ∃ x ∈ Q, ¬ x ^ 2 ∣ sigma 1 V := by
      obtain ⟨x0, hx0⟩ := hMne
      exact ⟨x0, hMQ x0 hx0, ((memM x0).1 hx0).2⟩
    obtain ⟨h2V, h4σ, h16, hJ4, hJsat4⟩ := hcrit hcr
    have hE' : (M.card ≤ 2 ∧ 4 * E ≤ (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J)) ∨
        (E ≤ (∏ x ∈ S, x) * J ∧ ∃ x ∈ M, 4 * E ≤ x * ((∏ x ∈ S, x) * J)) := by
      rcases hE with ⟨h1, h2⟩ | ⟨_, hc, h4⟩
      · obtain ⟨x1, hx1Q, hx1c, hx1⟩ := h2 hcr
        exact Or.inr ⟨h1, x1, (memM x1).2 ⟨hx1Q, hx1c⟩, hx1⟩
      · exact Or.inl ⟨hc, h4⟩
    have hM5 : ∀ x ∈ M, x % 2 = 1 ∧ 5 ≤ x := by
      intro x hx
      have h1 := (memM x).1 hx
      have h5 : 5 ≤ x := by
        by_contra hlt
        exact h1.2 (hsmall x h1.1 (by omega))
      rcases (hQp x h1.1).eq_two_or_odd with h2 | h2
      · omega
      · exact ⟨h2, h5⟩
    have hS4 : ∀ x ∈ S, 4 * x ^ 2 ∣ sigma 1 V := by
      intro x hx
      have h1 := (memS x).1 hx
      rcases (hQp x h1.1).eq_two_or_odd with h2 | h2
      · have h16' := h16 (by rw [← h2]; exact h1.1)
        have e16 : 4 * x ^ 2 = 16 := by rw [h2]; norm_num
        rw [e16]
        exact h16'
      · have hc : Nat.Coprime 4 (x ^ 2) :=
          (Nat.Coprime.pow_left 2 (coprime_four_of_odd (hQp x h1.1) h2)).symm
        exact hc.mul_dvd_of_dvd_of_dvd h4σ h1.2
    have hres := fclass_total_pp (E := E) (V := V) (J := J) M S hE0 hV hJ0 hJV hJE
      (fun x hx => hQJ x (hMQ x hx)) (fun x hx => hQJ x (hSQ x hx)) hstarVJ
      (fun y hy => hstarQJ y (hMQ y hy) ((memM y).1 hy).2) hJ4 hJsat4 hVs h4σ h2V hVW hMW
      (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
      (fun x hx => hQp x (hMQ x hx)) hM5
      (fun x hx => hQV x (hMQ x hx))
      (fun x hx => hQσ x (hMQ x hx)) (fun x hx => ((memM x).1 hx).2)
      hSp (fun x hx => hQV x (hSQ x hx)) hS4
      hVE (fun x hx => hQE x (hMQ x hx)) (fun x hx => hQE x (hSQ x hx))
      hE'
    have e : E * (∏ x ∈ M, x) * ((∏ x ∈ S, x) * J) * V = E * ((∏ x ∈ Q, x) * J) * V := by
      rw [← hSM]; ring
    rwa [e] at hres

end A248008

#print axioms A248008.class_free_V_pp
