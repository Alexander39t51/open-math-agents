import ClassChain

/-!
# A248008: every squarefree `n` whose primes are all `≡ 5 (mod 6)`

`class_all`: if `P` is a finite nonempty set of primes, all `≡ 5 (mod 6)`, then `n = ∏ P` has a
witness.  No condition on the collisions `x ∣ y + 1`.

New tool, `switch_merge_c` (universal switch).  In `switch_merge_H` the switched option for
`y ∈ R` was `m + n = D (y + 1) / y`, which needs `gcd(y + 1, V) = 1`.  Here it is
`m + n = D c / y` for a fixed `c` with `c ∣ y + 1` for all `y ∈ R` and `gcd(c, V) = 1`
(in the class, `c = 6`).  Only the factor `c` of `σ(y) = y + 1` is used, so nothing about the
other divisors of `y + 1` is needed; the price is the size condition `n y < c D`.  Two switched
options differ by `c D (y' - y) / (y y')`, a switched and a divisor option by
`D₀ (L c - h y) / y`, so a critical prime `x > y` kills at most one option.

`vclass_univ_E` is the same certificate for `n = E (∏ R) (∏ W) V` with a free cofactor `E`
coprime to the rest; it needs the sizes `6 E ∏ R ≤ ∏ W` and `E (∏ R) y ≤ 6 ∏ W`.

`class_all_sat`: extra primes `x ∉ P` (any residue, `2` and `3` included) with `6 x² ∣ q + 1`,
`q` the largest prime of `P`, may be multiplied in; they are saturated.  `class_two_mul`:
`n = 2 ∏ P` when the largest prime of `P` is `≡ 23 (mod 24)`.

`class_even`: `n = 2 ∏ P` has a witness unless every prime of `P` divides `q + 1`, `q` the largest
prime of `P` (kernel of size one).  Uses `L = 9`, divisor options `1, 3, 9` (`vclass_univ9`):
`D₀ = σ(K²) σ(V) / 9` keeps the full power of `2`, and `36 ∣ σ(V)` when the kernel has two primes,
so `2` is a saturated merged prime.

`class_even_all`: `n = 2 ∏ P` has a witness whenever the product of the primes other than the
largest one `q` is at least `12`.  For a kernel of size one, `2` is a free cofactor
(`vclass_univ_E` with `E = 2`, `vclass_total_univ_two`, `class_even_core`).  Left in the even
class: `n = 2 q`, `n = 10 q` with `5 ∣ q + 1`, `n = 22 q` with `11 ∣ q + 1` (older theorems, see
`ClassTwoMod3`).

`class_three`: `n = 3 ∏ P` has a witness unless every prime of `P` divides `q + 1`.  Same proof as
`class_even` with `L = 4`, divisor options `1, 2, 4` (`vclass_univ4`): `3` is a saturated merged
prime, `σ(9) = 13`.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
theorem switch_merge_c {E K V U D0 L c : ℕ} (X R H : Finset ℕ)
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
    (hprimes : ∀ x : ℕ, x.Prime → x ∣ K → x ∈ X ∨ x ^ 2 ∣ D0)
    (hsq : ∀ x : ℕ, x.Prime → x ∣ K → ¬ x ^ 2 ∣ E * (∏ y ∈ R, y) * K * V)
    (hXK : ∀ x ∈ X, x ∣ K)
    (hXH : ∀ x ∈ X, ∀ h ∈ H, ∀ h' ∈ H, h < h' → ¬ x ∣ h' - h)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, ∀ y' ∈ R, y < y' → ¬ x ∣ y' - y)
    (hXHR : ∀ x ∈ X, ∀ h ∈ H, ∀ y ∈ R, ¬ x ∣ (L * c - h * y) + (h * y - L * c)) :
    ∃ m : ℕ, 0 < m ∧
      m + E * (∏ y ∈ R, y) * K * V ∣ sigma 1 (m * (E * (∏ y ∈ R, y) * K * V)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hP] at hD0 hlt hsq hsz ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = E * P * K * V := ⟨_, rfl⟩
  rw [← hn] at hlt hsq hsz ⊢
  have hXn : ∀ x ∈ X, ¬ x ^ 2 ∣ n := fun x hx => hsq x (hXp x hx) (hXK x hx)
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
    have hsatD : ∀ p : ℕ, p.Prime → p ∣ K → p ^ 2 ∣ D0 → p ^ 2 ∣ Q * U * c := by
      intro p hp hpK hp2
      have h1 : p ^ 2 ∣ y * (Q * U * c) := by
        rw [hoyQ]; exact (hp2.mul_right L).mul_right _
      have hpy : ¬ p ∣ y := by
        intro hd
        have hpe : p = y := (Nat.prime_dvd_prime_iff_eq hp hyp).1 hd
        have hyK : y ∣ K := hpe ▸ hpK
        have := Nat.dvd_gcd (dvd_refl y) hyK
        rw [hRK y hy] at this
        exact hyp.one_lt.ne' (Nat.dvd_one.1 this)
      exact sq_dvd_of_mul hp hpy h1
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


open PQR in
set_option maxHeartbeats 4000000 in
theorem vclass_univ {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (h6V : Nat.Coprime 6 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 6 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 2)
    (hsize : 6 * ∏ y ∈ R, y ≤ ∏ x ∈ W, x)
    (hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize hsizeR ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hWp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ W := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hWp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ W, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod hp (hcl p hp hpV) W hWp hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 6 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_c (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (6 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 6) (c := 6) X R ({1, 2, 3} : Finset ℕ) hRp
    (fun x hx => hWp x (hXW hx))
    (by rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    cKV (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes (hRp y hy) (hWp x hx)).2 ?_
      intro heq
      exact hRu y hy (by rw [heq]; exact (hxK x hx).trans hWu))
    hRV
    (fun y hy => Nat.coprime_one_right _)
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR6 y hy; omega))
    h6V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) W hWp
      · rw [show (6 : ℕ) = 2 * 3 by norm_num]
        exact ndvd_mul hyp (ndvd_prime hyp Nat.prime_two (by omega))
          (ndvd_prime hyp Nat.prime_three (by omega)))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hWu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 6 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 6 * (1 * P * K * V) ≤ K ^ 2 * V := by
        have : 6 * P ≤ K := by rw [hP]; exact hsize
        calc 6 * (1 * P * K * V) = (6 * P) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = 6 * (sigma 1 (K ^ 2) * (P * u)) := by
        rw [hu, ← hP]; ring
      rw [e] at h2
      omega)
    (by
      intro y hy
      rw [← hP]
      have hPy : P * y ≤ K := by rw [hP]; exact hsizeR y hy
      have h1 : 1 * P * K * V * y ≤ K ^ 2 * V := by
        calc 1 * P * K * V * y = (P * y) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ hPy
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * (P * u) * 6 * 6 = 6 * (sigma 1 (K ^ 2) * sigma 1 V) := by
        rw [hu, ← hP]; ring
      rw [e]
      omega)
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hsat p (hmem p hp hpK) hpX) _) _))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ W.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase W (fun z => z) hx]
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
        exact hRu b hb (by rw [← this]; exact (hxK x hx).trans hWu)
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
        ((hxp.coprime_iff_not_dvd).1 (hWV x hx))))
    (fun x hx => hxK x (hXW hx))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx6 := hX6 x hx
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
      have hx6 := hX6 x hx
      have hy6 := hR6 y hy
      have hlt := hXR x hx y hy
      obtain ⟨k, hk⟩ := hd
      have hk3 : k ≤ 3 := by
        by_contra hcon
        have h4 : x * 4 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        rcases hh with rfl | rfl | rfl <;> omega
      rcases hh with rfl | rfl | rfl <;> interval_cases k <;> omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm

/-- A kernel of the collision graph `x → y ⇔ x ∣ y + 1`: an independent, absorbing subset. -/
lemma kernel_exists (P : Finset ℕ) (h6 : ∀ p ∈ P, p % 6 = 5) :
    ∃ T : Finset ℕ, T ⊆ P ∧ (∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1) ∧
      (∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1) := by
  classical
  revert h6
  refine Finset.induction_on_min P ?_ ?_
  · intro _
    exact ⟨∅, Finset.Subset.refl _, fun z hz => absurd hz (Finset.notMem_empty z),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩
  · intro a s ha ih h6
    obtain ⟨T, hTs, hind, habs⟩ := ih (fun p hp => h6 p (Finset.mem_insert_of_mem hp))
    have ha6 := h6 a (Finset.mem_insert_self a s)
    by_cases hex : ∃ z ∈ T, a ∣ z + 1
    · refine ⟨T, hTs.trans (Finset.subset_insert a s), hind, ?_⟩
      intro x hx hxT
      rcases Finset.mem_insert.1 hx with hxa | hxs
      · rw [hxa]; exact hex
      · exact habs x hxs hxT
    · refine ⟨insert a T, Finset.insert_subset_insert a hTs, ?_, ?_⟩
      · intro z hz w hw hd
        rcases Finset.mem_insert.1 hz with hza | hzT <;>
          rcases Finset.mem_insert.1 hw with hwa | hwT
        · rw [hza, hwa] at hd
          have h1 := (Nat.dvd_add_right (dvd_refl a)).1 hd
          have h2 := Nat.dvd_one.1 h1
          omega
        · rw [hza] at hd
          exact hex ⟨w, hwT, hd⟩
        · rw [hwa] at hd
          have hlt := ha z (hTs hzT)
          have hz6 := h6 z (Finset.mem_insert_of_mem (hTs hzT))
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · exact hind z hzT w hwT hd
      · intro x hx hxT
        rcases Finset.mem_insert.1 hx with hxa | hxs
        · rw [hxa] at hxT
          exact absurd (Finset.mem_insert_self _ T) hxT
        · obtain ⟨z, hz, hd⟩ := habs x hxs (fun h => hxT (Finset.mem_insert_of_mem h))
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩

open PQR in
set_option maxHeartbeats 2000000 in
/-- The class `≡ 5 (mod 6)` in full: `n = (∏ M) (∏ S) V`, with no condition on `x + 1`. -/
theorem vclass_total_univ {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h6 : 6 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hS6 : ∀ x ∈ S, x % 6 = 5) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, x ^ 2 ∣ sigma 1 V) (hne : (M ∪ S).Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  rcases Nat.lt_or_ge M.card 2 with hsmall | hbig
  · -- at most one critical prime: the divisor options `1, 2` suffice
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ : 2 ∣ sigma 1 V := dvd_trans (by norm_num) h6
    have hWp : ∀ x ∈ M ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x h
      · exact hSp x h
    have hW6 : ∀ x ∈ M ∪ S, x % 6 = 5 := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hM6 x h
      · exact hS6 x h
    have hWV : ∀ x ∈ M ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x h
      · exact hSV x h
    have hc2 : ∀ x ∈ M ∪ S, Nat.Coprime x 2 := fun x hx =>
      (Nat.coprime_primes (hWp x hx) Nat.prime_two).2 (by have := hW6 x hx; omega)
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc2 x (Finset.mem_union_left _ hx)).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := fun x hx =>
      (Nat.Coprime.pow_left 2 (hc2 x (Finset.mem_union_right _ hx))).dvd_of_dvd_mul_left
        (by rw [← hu]; exact hSs x hx)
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
    have hsize : 2 * ∏ y ∈ (∅ : Finset ℕ), y ≤ ∏ x ∈ M ∪ S, x := by
      obtain ⟨s0, hs0⟩ := hne
      have h1 : s0 ∣ ∏ x ∈ M ∪ S, x := Finset.dvd_prod_of_mem (fun z => z) hs0
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hWp x hx).pos)) h1
      have h3 := (hWp s0 hs0).two_le
      rw [Finset.prod_empty]
      omega
    have hres := vclass_switch_sat (V := V) (u := u) (M ∪ S) M (∅ : Finset ℕ) hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun y hy => absurd hy (Finset.notMem_empty y)) hWp
      (fun y hy => absurd hy (Finset.notMem_empty y))
      hM6 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega) hsize
    rw [Finset.prod_empty, one_mul, hW] at hres
    exact hres
  · -- two or more critical prime: the universal switch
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
    have hc6 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 6 := by
      intro x hx hx6
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes hx Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes hx Nat.prime_three).2 (by omega))
    have hR6c : Nat.Coprime 6 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc6 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 6 * (∏ y ∈ R, y) ∣ sigma 1 V := hR6c.mul_dvd_of_dvd_of_dvd h6 hRdvd
    have hu' : sigma 1 V = 6 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨6 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 6 = 5 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (6 * ∏ y ∈ R, y) := by
      intro x hx hx6 hxR
      exact Nat.Coprime.mul_right (hc6 x hx hx6)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM6 x (hXM x hx))
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hc := hcop x (hSp x hx) (hS6 x hx)
        (fun y hy heq => hRS y hy (by rw [← heq]; exact hx))
      have h1 : x ^ 2 ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hSs x hx
      exact (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hxs6 : 6 ≤ xs := by
      have hEne : (M.erase xs).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hxsM]; omega)
      obtain ⟨w, hw⟩ := hEne
      have h1 := hEM w hw
      have h2 := hM6 w h1.1
      omega
    have hsize : 6 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
      refine le_trans ?_ hXle
      rw [hXprod]
      exact Nat.mul_le_mul hxs6 hRX'
    have hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
      intro y hy
      refine le_trans ?_ hXle
      rw [hXprod, mul_comm xs]
      have hylt := (hEM y (hRE y hy)).2
      exact Nat.mul_le_mul hRX' (by omega)
    have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- **Every squarefree `n` whose prime factors are all `≡ 5 (mod 6)` has a witness.** -/
theorem class_all (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + ∏ p ∈ P, p ∣ sigma 1 (m * ∏ p ∈ P, p) := by
  classical
  obtain ⟨T, hTP, hind, habs⟩ := kernel_exists P h6
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b (hTP hb)
    omega
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h6σ : 6 ∣ sigma 1 V := by
    rw [hσ]
    have := h6 t0 (hTP ht0)
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
  have h6V : Nat.Coprime 6 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    have := h6 z (hTP hz)
    have h2 : Nat.Coprime z 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
    exact h2.symm
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · -- no collision at all: `m = σ(n) - n`
    have hres := saturated_merge (K := 1) (V := V) one_pos hV (by omega)
      (Nat.coprime_one_left _)
      (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')
      (by
        have h1 : sigma 1 (1 ^ 2) = 1 := by simp
        rw [h1, one_mul]
        exact hVs)
    rw [one_mul] at hres
    rw [← hPAT, hA0, Finset.prod_empty, one_mul, ← hVdef]
    exact hres
  · obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
      rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
    have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hS, Finset.mem_filter]
    have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hM, Finset.mem_filter]
    have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
    have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
    have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
    have hMSne : (M ∪ S).Nonempty := by
      obtain ⟨x0, hx0⟩ := hAne
      by_cases h : x0 ^ 2 ∣ sigma 1 V
      · exact ⟨x0, Finset.mem_union_right _ ((memS x0).2 ⟨hx0, h⟩)⟩
      · exact ⟨x0, Finset.mem_union_left _ ((memM x0).2 ⟨hx0, h⟩)⟩
    have hres := vclass_total_univ (V := V) M S hV hVs hcl h6σ h6V
      (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
      (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
      (fun x hx => hAV x (hMA x hx))
      (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
      (fun x hx => hAp x (hSA x hx)) (fun x hx => hA6 x (hSA x hx))
      (fun x hx => hAV x (hSA x hx)) (fun x hx => ((memS x).1 hx).2) hMSne
    have e : (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = ∏ x ∈ P, x := by
      rw [← hPAT, ← hSM, ← hVdef]; ring
    rwa [e] at hres

/-- The same statement for a natural number `n`. -/
theorem class_all_nat (n : ℕ) (hn : Squarefree n) (h1 : 1 < n)
    (h6 : ∀ p : ℕ, p.Prime → p ∣ n → p % 6 = 5) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n) := by
  have h := class_all n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => h6 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    (Nat.nonempty_primeFactors.2 h1)
  rwa [Nat.prod_primeFactors_of_squarefree hn] at h

open PQR in
set_option maxHeartbeats 4000000 in
/-- `vclass_univ` with a free cofactor `E`: `n = E (∏ R) (∏ W) V`. -/
theorem vclass_univ_E {E V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (h6V : Nat.Coprime 6 V) (hE : 0 < E)
    (hWE : ∀ x ∈ W, Nat.Coprime x E) (hVE : Nat.Coprime V E) (hRE : ∀ y ∈ R, Nat.Coprime y E)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 6 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 2)
    (hsize : 6 * (E * ∏ y ∈ R, y) ≤ ∏ x ∈ W, x)
    (hsizeR : ∀ y ∈ R, E * (∏ y ∈ R, y) * y ≤ 6 * ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + E * (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣
        sigma 1 (m * (E * (∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize hsizeR ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hWp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ W := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hWp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ W, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod hp (hcl p hp hpV) W hWp hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have h1 : 6 * (E * P) ≤ K := by rw [hP]; exact hsize
      have h2 : 0 < E * P := Nat.mul_pos hE hPpos
      omega
    exact lt_sigma (by nlinarith)
  have cKE : Nat.Coprime K E := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWE x hx)
  have hres := switch_merge_c (E := E) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (6 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 6) (c := 6) X R ({1, 2, 3} : Finset ℕ) hRp
    (fun x hx => hWp x (hXW hx))
    (by rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide]; omega) (by norm_num)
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
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes (hRp y hy) (hWp x hx)).2 ?_
      intro heq
      exact hRu y hy (by rw [heq]; exact (hxK x hx).trans hWu))
    hRV
    hRE
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR6 y hy; omega))
    h6V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) W hWp
      · rw [show (6 : ℕ) = 2 * 3 by norm_num]
        exact ndvd_mul hyp (ndvd_prime hyp Nat.prime_two (by omega))
          (ndvd_prime hyp Nat.prime_three (by omega)))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hWu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 6 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 6 * (E * P * K * V) ≤ K ^ 2 * V := by
        have : 6 * (E * P) ≤ K := by rw [hP]; exact hsize
        calc 6 * (E * P * K * V) = (6 * (E * P)) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = 6 * (sigma 1 (K ^ 2) * (P * u)) := by
        rw [hu, ← hP]; ring
      rw [e] at h2
      omega)
    (by
      intro y hy
      rw [← hP]
      have hPy : E * P * y ≤ 6 * K := by rw [hP]; exact hsizeR y hy
      have h1 : E * P * K * V * y ≤ 6 * (K ^ 2 * V) := by
        calc E * P * K * V * y = (E * P * y) * (K * V) := by ring
          _ ≤ (6 * K) * (K * V) := Nat.mul_le_mul_right _ hPy
          _ = 6 * (K ^ 2 * V) := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * (P * u) * 6 * 6 = 6 * (sigma 1 (K ^ 2) * sigma 1 V) := by
        rw [hu, ← hP]; ring
      rw [e]
      omega)
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hsat p (hmem p hp hpK) hpX) _) _))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ W.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase W (fun z => z) hx]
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
        exact hRu b hb (by rw [← this]; exact (hxK x hx).trans hWu)
      have e : E * (∏ y ∈ R, y) * K * V =
          x * (E * ((∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V)) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp ((hxp.coprime_iff_not_dvd).1 (hWE x hx))
        (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
          ((hxp.coprime_iff_not_dvd).1 (hWV x hx)))))
    (fun x hx => hxK x (hXW hx))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx6 := hX6 x hx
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
      have hx6 := hX6 x hx
      have hy6 := hR6 y hy
      have hlt := hXR x hx y hy
      obtain ⟨k, hk⟩ := hd
      have hk3 : k ≤ 3 := by
        by_contra hcon
        have h4 : x * 4 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        rcases hh with rfl | rfl | rfl <;> omega
      rcases hh with rfl | rfl | rfl <;> interval_cases k <;> omega)
  obtain ⟨m, hm0, hm⟩ := hres
  exact ⟨m, hm0, hm⟩

open PQR in
set_option maxHeartbeats 2000000 in
/-- `vclass_total_univ` with arbitrary saturated primes `S` (`2` and `3` allowed):
the hypothesis is `6 x² ∣ σ(V)`. -/
theorem vclass_total_univ' {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h6 : 6 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, 6 * x ^ 2 ∣ sigma 1 V) (hne : (M ∪ S).Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  rcases Nat.lt_or_ge M.card 2 with hsmall | hbig
  · -- at most one critical prime: the divisor options `1, 2` suffice
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ : 2 ∣ sigma 1 V := dvd_trans (by norm_num) h6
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
    have hc2 : ∀ x ∈ M, Nat.Coprime x 2 := fun x hx =>
      (Nat.coprime_primes (hMp x hx) Nat.prime_two).2 (by have := hM6 x hx; omega)
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc2 x hx).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      obtain ⟨k, hk⟩ := hSs x hx
      exact ⟨3 * k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
        (by rw [← hu, hk]; ring)⟩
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
    have hsize : 2 * ∏ y ∈ (∅ : Finset ℕ), y ≤ ∏ x ∈ M ∪ S, x := by
      obtain ⟨s0, hs0⟩ := hne
      have h1 : s0 ∣ ∏ x ∈ M ∪ S, x := Finset.dvd_prod_of_mem (fun z => z) hs0
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hWp x hx).pos)) h1
      have h3 := (hWp s0 hs0).two_le
      rw [Finset.prod_empty]
      omega
    have hres := vclass_switch_sat (V := V) (u := u) (M ∪ S) M (∅ : Finset ℕ) hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun y hy => absurd hy (Finset.notMem_empty y)) hWp
      (fun y hy => absurd hy (Finset.notMem_empty y))
      hM6 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega) hsize
    rw [Finset.prod_empty, one_mul, hW] at hres
    exact hres
  · -- two or more critical prime: the universal switch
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
    have hc6 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 6 := by
      intro x hx hx6
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes hx Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes hx Nat.prime_three).2 (by omega))
    have hR6c : Nat.Coprime 6 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc6 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 6 * (∏ y ∈ R, y) ∣ sigma 1 V := hR6c.mul_dvd_of_dvd_of_dvd h6 hRdvd
    have hu' : sigma 1 V = 6 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨6 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 6 = 5 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (6 * ∏ y ∈ R, y) := by
      intro x hx hx6 hxR
      exact Nat.Coprime.mul_right (hc6 x hx hx6)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM6 x (hXM x hx))
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hxR : Nat.Coprime x (∏ y ∈ R, y) := Nat.Coprime.prod_right (fun y hy =>
        (Nat.coprime_primes (hSp x hx) (hMp y (hRM y hy))).2
          (fun heq => hRS y hy (by rw [← heq]; exact hx)))
      obtain ⟨k, hk⟩ := hSs x hx
      have h1 : x ^ 2 ∣ (∏ y ∈ R, y) * u :=
        ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6) (by rw [← hu', hk]; ring)⟩
      exact (Nat.Coprime.pow_left 2 hxR).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hxs6 : 6 ≤ xs := by
      have hEne : (M.erase xs).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hxsM]; omega)
      obtain ⟨w, hw⟩ := hEne
      have h1 := hEM w hw
      have h2 := hM6 w h1.1
      omega
    have hsize : 6 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
      refine le_trans ?_ hXle
      rw [hXprod]
      exact Nat.mul_le_mul hxs6 hRX'
    have hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
      intro y hy
      refine le_trans ?_ hXle
      rw [hXprod, mul_comm xs]
      have hylt := (hEM y (hRE y hy)).2
      exact Nat.mul_le_mul hRX' (by omega)
    have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- `class_all` with extra saturated primes: `n = (∏ S0) (∏ P)`, where `P` is as in `class_all`
and every prime `x ∈ S0` is outside `P` and has `6 x² ∣ q + 1` for the largest prime `q` of `P`
(which always lies in the kernel). -/
theorem class_all_sat (P S0 : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hS0p : ∀ x ∈ S0, x.Prime) (hS0P : ∀ x ∈ S0, x ∉ P)
    (hS0 : ∀ x ∈ S0, 6 * x ^ 2 ∣ P.max' hne + 1) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ S0, x) * ∏ p ∈ P, p ∣
      sigma 1 (m * ((∏ x ∈ S0, x) * ∏ p ∈ P, p)) := by
  classical
  rcases S0.eq_empty_or_nonempty with hS0e | hS0ne
  · rw [hS0e, Finset.prod_empty, one_mul]
    exact class_all P hP h6 hne
  · obtain ⟨T, hTP, hind, habs⟩ := kernel_exists P h6
    obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
    have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
    have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
      rw [hA]; exact Finset.prod_sdiff hTP
    have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
    have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
    obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
    have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
    have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
    have hVs : Nat.Coprime V (sigma 1 V) := by
      rw [hσ, hVdef]
      refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
      exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
    have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
      intro p hp hpV
      rw [hVdef] at hpV
      obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
      have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
      have := h6 b (hTP hb)
      omega
    have hTne : T.Nonempty := by
      obtain ⟨p0, hp0⟩ := hne
      by_cases h : p0 ∈ T
      · exact ⟨p0, h⟩
      · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
        exact ⟨z, hz⟩
    obtain ⟨t0, ht0⟩ := hTne
    have h6σ : 6 ∣ sigma 1 V := by
      rw [hσ]
      have := h6 t0 (hTP ht0)
      exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
        (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
    have h6V : Nat.Coprime 6 V := by
      rw [hVdef]
      refine Nat.Coprime.prod_right (fun z hz => ?_)
      have := h6 z (hTP hz)
      have h2 : Nat.Coprime z 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num]
        exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
          ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
      exact h2.symm
    have hV1 : 1 < V := by
      have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
      have h2' := Nat.le_of_dvd hV h1
      have := (hTp t0 ht0).two_le
      omega
    have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
      intro x hx
      obtain ⟨hxP, hxT⟩ := (memA x).1 hx
      obtain ⟨z, hz, hd⟩ := habs x hxP hxT
      rw [hσ]
      exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
    have hAV : ∀ x ∈ A, Nat.Coprime x V := by
      intro x hx
      rw [hVdef]
      refine Nat.Coprime.prod_right (fun z hz => ?_)
      refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
      intro heq
      rw [heq] at hx
      exact ((memA z).1 hx).2 hz
    have hgT : P.max' hne ∈ T := by
      by_contra hcon
      obtain ⟨z, hz, hd⟩ := habs _ (Finset.max'_mem P hne) hcon
      have hzle : z ≤ P.max' hne := Finset.le_max' P z (hTP hz)
      have hg6 := h6 _ (Finset.max'_mem P hne)
      have hz6 := h6 z (hTP hz)
      have hle := Nat.le_of_dvd (by omega) hd
      have hcase : z + 1 = P.max' hne ∨ z + 1 = P.max' hne + 1 := by omega
      rcases hcase with h | h
      · omega
      · have hzeq : z = P.max' hne := by omega
        rw [hzeq] at hz
        exact hcon hz
    obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
      rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
    have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hS, Finset.mem_filter]
    have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hM, Finset.mem_filter]
    have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
    have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
    have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
    have hSS0 : Disjoint S S0 := Finset.disjoint_left.2
      (fun x hxS hx0 => hS0P x hx0 ((memA x).1 (hSA x hxS)).1)
    have hprodS : ∏ x ∈ S ∪ S0, x = (∏ x ∈ S, x) * ∏ x ∈ S0, x := Finset.prod_union hSS0
    have hres := vclass_total_univ' (V := V) M (S ∪ S0) hV hVs hcl h6σ h6V
      (Finset.disjoint_left.2 (fun x hxM hxS => by
        rcases Finset.mem_union.1 hxS with h | h
        · exact ((memM x).1 hxM).2 ((memS x).1 h).2
        · exact hS0P x h ((memA x).1 (hMA x hxM)).1))
      (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
      (fun x hx => hAV x (hMA x hx))
      (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · exact hAp x (hSA x h)
        · exact hS0p x h)
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · exact hAV x (hSA x h)
        · rw [hVdef]
          refine Nat.Coprime.prod_right (fun z hz => ?_)
          refine (Nat.coprime_primes (hS0p x h) (hTp z hz)).2 ?_
          intro heq
          exact hS0P x h (by rw [heq]; exact hTP hz))
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · have hx6 := hA6 x (hSA x h)
          have hxp := hAp x (hSA x h)
          have c1 : Nat.Coprime 6 x := by
            have h2 : Nat.Coprime x 6 := by
              rw [show (6 : ℕ) = 2 * 3 by norm_num]
              exact Nat.Coprime.mul_right ((Nat.coprime_primes hxp Nat.prime_two).2 (by omega))
                ((Nat.coprime_primes hxp Nat.prime_three).2 (by omega))
            exact h2.symm
          exact (Nat.Coprime.pow_right 2 c1).mul_dvd_of_dvd_of_dvd h6σ ((memS x).1 h).2
        · rw [hσ]
          exact (hS0 x h).trans (Finset.dvd_prod_of_mem (fun z => z + 1) hgT))
      (by
        obtain ⟨x0, hx0⟩ := hS0ne
        exact ⟨x0, Finset.mem_union_right _ (Finset.mem_union_right _ hx0)⟩)
    have e : (∏ x ∈ M, x) * (∏ x ∈ S ∪ S0, x) * V = (∏ x ∈ S0, x) * ∏ x ∈ P, x := by
      rw [hprodS, ← hPAT, ← hSM, ← hVdef]; ring
    rwa [e] at hres

/-- Even numbers in the class: `n = 2 ∏ P`, primes of `P` all `≡ 5 (mod 6)`, the largest one
`≡ 23 (mod 24)`. -/
theorem class_two_mul (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hmax : P.max' hne % 24 = 23) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * ∏ p ∈ P, p ∣ sigma 1 (m * (2 * ∏ p ∈ P, p)) := by
  have h := class_all_sat P {2} hP h6 hne
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact Nat.prime_two)
    (fun x hx hxP => by
      rw [Finset.mem_singleton.1 hx] at hxP
      exact absurd (h6 2 hxP) (by norm_num))
    (fun x hx => by
      rw [Finset.mem_singleton.1 hx]
      exact Nat.dvd_of_mod_eq_zero (by omega))
  rwa [Finset.prod_singleton] at h

open PQR in
set_option maxHeartbeats 4000000 in
/-- `vclass_univ` with `L = 9` and divisor options `1, 3, 9`: here `D₀ = σ(K²) σ(V) / 9` keeps the
full power of `2`, so `2` may be a saturated prime of `W`. -/
theorem vclass_univ9 {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (h6V : Nat.Coprime 6 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 9 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 2)
    (hsize : 9 * ∏ y ∈ R, y ≤ ∏ x ∈ W, x)
    (hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize hsizeR ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hWp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ W := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hWp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ W, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod hp (hcl p hp hpV) W hWp hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 9 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_c (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (9 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 9) (c := 6) X R ({1, 3, 9} : Finset ℕ) hRp
    (fun x hx => hWp x (hXW hx))
    (by rw [show ({1, 3, 9} : Finset ℕ).card = 3 by decide]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> norm_num)
    cKV (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes (hRp y hy) (hWp x hx)).2 ?_
      intro heq
      exact hRu y hy (by rw [heq]; exact (hxK x hx).trans hWu))
    hRV
    (fun y hy => Nat.coprime_one_right _)
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR6 y hy; omega))
    h6V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) W hWp
      · rw [show (9 : ℕ) = 3 * 3 by norm_num]
        exact ndvd_mul hyp (ndvd_prime hyp Nat.prime_three (by omega))
          (ndvd_prime hyp Nat.prime_three (by omega)))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hWu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 9 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 9 * (1 * P * K * V) ≤ K ^ 2 * V := by
        have : 9 * P ≤ K := by rw [hP]; exact hsize
        calc 9 * (1 * P * K * V) = (9 * P) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = 9 * (sigma 1 (K ^ 2) * (P * u)) := by
        rw [hu, ← hP]; ring
      rw [e] at h2
      omega)
    (by
      intro y hy
      rw [← hP]
      have hPy : P * y ≤ K := by rw [hP]; exact hsizeR y hy
      have h1 : 1 * P * K * V * y ≤ K ^ 2 * V := by
        calc 1 * P * K * V * y = (P * y) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ hPy
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * (P * u) * 9 * 6 = 6 * (sigma 1 (K ^ 2) * sigma 1 V) := by
        rw [hu, ← hP]; ring
      rw [e]
      omega)
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hsat p (hmem p hp hpK) hpX) _) _))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ W.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase W (fun z => z) hx]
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
        exact hRu b hb (by rw [← this]; exact (hxK x hx).trans hWu)
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
        ((hxp.coprime_iff_not_dvd).1 (hWV x hx))))
    (fun x hx => hxK x (hXW hx))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx6 := hX6 x hx
      have hle := Nat.le_of_dvd (by omega) hd
      have hx5 : x = 5 := by
        rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega
      obtain ⟨k, hk⟩ := hd
      rw [hx5] at hk
      rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
    (by
      intro x hx y hy y' hy' hlt hd
      have := hXR x hx y' hy'
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
    (by
      intro x hx h hh y hy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      have hx6 := hX6 x hx
      have hy6 := hR6 y hy
      have hlt := hXR x hx y hy
      obtain ⟨k, hk⟩ := hd
      have hk3 : k ≤ 8 := by
        by_contra hcon
        have h4 : x * 9 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        rcases hh with rfl | rfl | rfl <;> omega
      rcases hh with rfl | rfl | rfl <;> interval_cases k <;> omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm

open PQR in
set_option maxHeartbeats 2000000 in
/-- Even version of `vclass_total_univ`: `2 ∈ S` is a saturated prime, `L = 9`. -/
theorem vclass_total_univ9 {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h9 : 9 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, 9 * x ^ 2 ∣ sigma 1 V) (h2S : 2 ∈ S)
    (hK9 : 9 ≤ ∏ x ∈ M ∪ S, x) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · -- no critical prime
    subst hM0
    obtain ⟨u, hu⟩ := h9
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      obtain ⟨k, hk⟩ := hSs x hx
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9) (by rw [← hu, hk]; ring)⟩
    have hWu : (∏ x ∈ S, x) ∣ u :=
      Finset.prod_primes_dvd u (fun x hx => Nat.prime_iff.1 (hSp x hx))
        (fun x hx => dvd_trans (dvd_pow_self x (by norm_num)) (hSu x hx))
    have hres := vclass_univ9 (V := V) (u := u) S (∅ : Finset ℕ) (∅ : Finset ℕ) hV hVs hcl
      (Finset.empty_subset S) hSV (fun y hy => absurd hy (Finset.notMem_empty y)) h6V
      hSp (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu (fun x hx _ => hSu x hx) (fun y hy => absurd hy (Finset.notMem_empty y))
      (by simp)
      (by rw [Finset.prod_empty, mul_one]; rw [Finset.empty_union] at hK9; exact hK9)
      (fun y hy => absurd hy (Finset.notMem_empty y))
    exact hres
  · obtain ⟨xs, hxs⟩ : ∃ xs, xs = M.max' hMne := ⟨_, rfl⟩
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
    have hc9 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 9 := by
      intro x hx hx6
      have c3 : Nat.Coprime x 3 := (Nat.coprime_primes hx Nat.prime_three).2 (by omega)
      rw [show (9 : ℕ) = 3 * 3 by norm_num]
      exact Nat.Coprime.mul_right c3 c3
    have hR9c : Nat.Coprime 9 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc9 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 9 * (∏ y ∈ R, y) ∣ sigma 1 V := hR9c.mul_dvd_of_dvd_of_dvd h9 hRdvd
    have hu' : sigma 1 V = 9 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨9 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hxp := hMp x (hXM x hx)
      have hc : Nat.Coprime x (9 * ∏ y ∈ R, y) :=
        Nat.Coprime.mul_right (hc9 x hxp (hM6 x (hXM x hx)))
          (Nat.Coprime.prod_right (fun y hy =>
            (Nat.coprime_primes hxp (hMp y (hRM y hy))).2
              (by have := hOX x hx y hy; omega)))
      have h1 : x ∣ 9 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hxR : Nat.Coprime x (∏ y ∈ R, y) := Nat.Coprime.prod_right (fun y hy =>
        (Nat.coprime_primes (hSp x hx) (hMp y (hRM y hy))).2
          (fun heq => hRS y hy (by rw [← heq]; exact hx)))
      obtain ⟨k, hk⟩ := hSs x hx
      have h1 : x ^ 2 ∣ (∏ y ∈ R, y) * u :=
        ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9) (by rw [← hu', hk]; ring)⟩
      exact (Nat.Coprime.pow_left 2 hxR).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => (hSp x hx).pos)
    have hS2 : 2 ≤ ∏ x ∈ S, x :=
      Nat.le_of_dvd hSpos (Finset.dvd_prod_of_mem (fun z => z) h2S)
    have hXle : ∏ x ∈ X, x ≤ ∏ x ∈ X ∪ S, x := by
      rw [hWX]
      exact Nat.le_mul_of_pos_right _ hSpos
    have hbounds := prod_lower_le (X := X') (R := R) hO
      (fun x hx => (hMp x (hEM x (hX'M x hx)).1).two_le) (fun y hy => (hMp y (hRM y hy)).pos)
    have hRX' : ∏ y ∈ R, y ≤ ∏ x ∈ X', x := hbounds.1 (by omega)
    have hxs5 : 5 ≤ xs := by have := hM6 xs hxsM; omega
    have hX5 : 5 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x := by
      rw [hXprod]; exact Nat.mul_le_mul hxs5 hRX'
    have hsize : 9 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
      rw [hWX]
      calc 9 * ∏ y ∈ R, y ≤ (5 * ∏ y ∈ R, y) * 2 := by omega
        _ ≤ (∏ x ∈ X, x) * ∏ x ∈ S, x := Nat.mul_le_mul hX5 hS2
    have hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
      intro y hy
      refine le_trans ?_ hXle
      rw [hXprod, mul_comm xs]
      have hylt := (hEM y (hRE y hy)).2
      exact Nat.mul_le_mul hRX' (by omega)
    have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ9 (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- **Even numbers in the class.**  `n = 2 ∏ P`, the primes of `P` all `≡ 5 (mod 6)`, `q` the largest
one.  If some prime of `P` other than `q` does not divide `q + 1`, then `n` has a witness.
(Then the kernel has at least two primes, so `36 ∣ σ(V)` and `2` is saturated for `L = 9`.) -/
theorem class_even (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hp : ∃ p ∈ P, p ≠ P.max' hne ∧ ¬ p ∣ P.max' hne + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * ∏ p ∈ P, p ∣ sigma 1 (m * (2 * ∏ p ∈ P, p)) := by
  classical
  obtain ⟨T, hTP, hind, habs⟩ := kernel_exists P h6
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b (hTP hb)
    omega
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h6σ : 6 ∣ sigma 1 V := by
    rw [hσ]
    have := h6 t0 (hTP ht0)
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
  have h6V : Nat.Coprime 6 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    have := h6 z (hTP hz)
    have h2 : Nat.Coprime z 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
    exact h2.symm
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  have hgT : P.max' hne ∈ T := by
    by_contra hcon
    obtain ⟨z, hz, hd⟩ := habs _ (Finset.max'_mem P hne) hcon
    have hzle : z ≤ P.max' hne := Finset.le_max' P z (hTP hz)
    have hg6 := h6 _ (Finset.max'_mem P hne)
    have hz6 := h6 z (hTP hz)
    have hle := Nat.le_of_dvd (by omega) hd
    have hcase : z + 1 = P.max' hne ∨ z + 1 = P.max' hne + 1 := by omega
    rcases hcase with h | h
    · omega
    · have hzeq : z = P.max' hne := by omega
      rw [hzeq] at hz
      exact hcon hz
  obtain ⟨p, hpP, hpq, hpd⟩ := hp
  obtain ⟨z, hzT, hzq⟩ : ∃ z ∈ T, z ≠ P.max' hne := by
    by_cases hpT : p ∈ T
    · exact ⟨p, hpT, hpq⟩
    · obtain ⟨z, hz, hd⟩ := habs p hpP hpT
      exact ⟨z, hz, fun h => hpd (by rw [← h]; exact hd)⟩
  have h36 : 36 ∣ sigma 1 V := by
    rw [hσ, ← Finset.mul_prod_erase T (fun w => w + 1) hgT]
    have hq6 := h6 _ (Finset.max'_mem P hne)
    have hz6 := h6 z (hTP hzT)
    have h1 : 6 ∣ P.max' hne + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 6 ∣ ∏ w ∈ T.erase (P.max' hne), (w + 1) :=
      (Nat.dvd_of_mod_eq_zero (by omega) : 6 ∣ z + 1).trans
        (Finset.dvd_prod_of_mem (fun w => w + 1) (Finset.mem_erase.2 ⟨hzq, hzT⟩))
    exact Dvd.dvd.trans (dvd_of_eq (by norm_num : (36 : ℕ) = 6 * 6)) (Nat.mul_dvd_mul h1 h2)
  have h9 : 9 ∣ sigma 1 V := dvd_trans (by norm_num) h36
  have h22 : 2 * 2 ∣ sigma 1 V := dvd_trans (by norm_num) h36
  have hc2V : Nat.Coprime 2 V := Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 6) h6V
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · -- no collision among the odd primes: `m = 7 σ(V) - 2 V`
    have hW2 : ∀ x ∈ ({2} : Finset ℕ), x.Prime := fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact Nat.prime_two
    have hcV7 : Nat.Coprime V (sigma 1 (2 ^ 2)) := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpV hps
      have h := not_dvd_sigma_sq_prod hp (hcl p hp hpV) ({2} : Finset ℕ) hW2
      rw [Finset.prod_singleton] at h
      exact h hps
    have hres := saturated_merge (K := 2) (V := V) (by norm_num) hV (by omega) hc2V
      (fun x hx h => by
        have hx2 : x = 2 := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 h
        rw [hx2]
        exact dvd_mul_of_dvd_right h22 _)
      (Nat.Coprime.mul_right hcV7 hVs)
    rw [← hPAT, hA0, Finset.prod_empty, one_mul, ← hVdef]
    exact hres
  · obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
      rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
    have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hS, Finset.mem_filter]
    have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hM, Finset.mem_filter]
    have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
    have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
    have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
    have h2A : (2 : ℕ) ∉ A := fun h => absurd (hA6 2 h) (by norm_num)
    have h2S' : (2 : ℕ) ∉ S := fun h => h2A (hSA 2 h)
    have hprodS : ∏ x ∈ insert 2 S, x = 2 * ∏ x ∈ S, x := Finset.prod_insert h2S'
    have hdisj : Disjoint M (insert 2 S) := Finset.disjoint_left.2 (fun x hxM hxS => by
      rcases Finset.mem_insert.1 hxS with h | h
      · rw [h] at hxM; exact h2A (hMA 2 hxM)
      · exact ((memM x).1 hxM).2 ((memS x).1 h).2)
    have hK9 : 9 ≤ ∏ x ∈ M ∪ insert 2 S, x := by
      rw [Finset.prod_union hdisj, hprodS]
      obtain ⟨x0, hx0⟩ := hAne
      have h1 : x0 ∣ ∏ x ∈ A, x := Finset.dvd_prod_of_mem (fun z => z) hx0
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hAp x hx).pos)) h1
      have h3 := hA6 x0 hx0
      have h4 : (∏ x ∈ M, x) * (2 * ∏ x ∈ S, x) = 2 * ∏ x ∈ A, x := by rw [← hSM]; ring
      rw [h4]
      omega
    have hres := vclass_total_univ9 (V := V) M (insert 2 S) hV hVs hcl h9 h6V hdisj
      (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
      (fun x hx => hAV x (hMA x hx))
      (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact Nat.prime_two
        · exact hAp x (hSA x h))
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact hc2V
        · exact hAV x (hSA x h))
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact dvd_trans (by norm_num) h36
        · have hx6 := hA6 x (hSA x h)
          have hxp := hAp x (hSA x h)
          have c3 : Nat.Coprime x 3 := (Nat.coprime_primes hxp Nat.prime_three).2 (by omega)
          have c9 : Nat.Coprime x 9 := by
            rw [show (9 : ℕ) = 3 * 3 by norm_num]
            exact Nat.Coprime.mul_right c3 c3
          exact (Nat.Coprime.pow_right 2 c9.symm).mul_dvd_of_dvd_of_dvd h9 ((memS x).1 h).2)
      (Finset.mem_insert_self 2 S) hK9
    have e : (∏ x ∈ M, x) * (∏ x ∈ insert 2 S, x) * V = 2 * ∏ x ∈ P, x := by
      rw [hprodS, ← hPAT, ← hSM, ← hVdef]; ring
    rwa [e] at hres

open PQR in
set_option maxHeartbeats 2000000 in
/-- Even version with `2` as a free cofactor: `n = 2 (∏ M) (∏ S) V`, provided `∏ (M ∪ S) ≥ 12`.
No `2`-adic condition on `σ(V)`. -/
theorem vclass_total_univ_two {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h6 : 6 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hS6 : ∀ x ∈ S, x % 6 = 5) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, x ^ 2 ∣ sigma 1 V) (hK12 : 12 ≤ ∏ x ∈ M ∪ S, x) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * (2 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  have hV2 : Nat.Coprime V 2 := (Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 6) h6V).symm
  rcases Nat.lt_or_ge M.card 2 with hsmall | hbig
  · -- at most one critical prime: no switch needed
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ := h6
    have hWp : ∀ x ∈ M ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x h
      · exact hSp x h
    have hW6 : ∀ x ∈ M ∪ S, x % 6 = 5 := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hM6 x h
      · exact hS6 x h
    have hWV : ∀ x ∈ M ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x h
      · exact hSV x h
    have hc6 : ∀ x ∈ M ∪ S, Nat.Coprime x 6 := fun x hx => by
      have hx6 := hW6 x hx
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hWp x hx) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hWp x hx) Nat.prime_three).2 (by omega))
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc6 x (Finset.mem_union_left _ hx)).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := fun x hx =>
      (Nat.Coprime.pow_left 2 (hc6 x (Finset.mem_union_right _ hx))).dvd_of_dvd_mul_left
        (by rw [← hu]; exact hSs x hx)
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
    have hres := vclass_univ_E (E := 2) (V := V) (u := u) (M ∪ S) M (∅ : Finset ℕ) hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y)) h6V
      (by norm_num)
      (fun x hx => (Nat.coprime_primes (hWp x hx) Nat.prime_two).2
        (by have := hW6 x hx; omega))
      hV2 (fun y hy => absurd hy (Finset.notMem_empty y))
      hWp (fun y hy => absurd hy (Finset.notMem_empty y))
      hM6 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega)
      (by rw [Finset.prod_empty]; omega)
      (fun y hy => absurd hy (Finset.notMem_empty y))
    have e : 2 * (∏ y ∈ (∅ : Finset ℕ), y) * (∏ x ∈ M ∪ S, x) * V =
        2 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [Finset.prod_empty, hW]; ring
    rwa [e] at hres
  · -- two or more critical prime: the universal switch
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
    have hc6 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 6 := by
      intro x hx hx6
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes hx Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes hx Nat.prime_three).2 (by omega))
    have hR6c : Nat.Coprime 6 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc6 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 6 * (∏ y ∈ R, y) ∣ sigma 1 V := hR6c.mul_dvd_of_dvd_of_dvd h6 hRdvd
    have hu' : sigma 1 V = 6 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨6 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 6 = 5 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (6 * ∏ y ∈ R, y) := by
      intro x hx hx6 hxR
      exact Nat.Coprime.mul_right (hc6 x hx hx6)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM6 x (hXM x hx))
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hc := hcop x (hSp x hx) (hS6 x hx)
        (fun y hy heq => hRS y hy (by rw [← heq]; exact hx))
      have h1 : x ^ 2 ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hSs x hx
      exact (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hEne : (M.erase xs).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hxsM]; omega)
    have hxs11 : 11 ≤ xs := by
      obtain ⟨w, hw⟩ := hEne
      have h1 := hEM w hw
      have h2 := hM6 w h1.1
      have h3 := hM6 xs hxsM
      omega
    have hX12 : 12 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x := by
      rw [hXprod]
      rcases hC with hC | hC
      · have hRne : R.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hR0
          have hX0 : X' = ∅ := Finset.card_eq_zero.1 (by rw [hC, hR0, Finset.card_empty])
          rw [← hU, hX0, hR0, Finset.empty_union] at hEne
          exact Finset.not_nonempty_empty hEne
        have hX'ne : X'.Nonempty := Finset.card_pos.1 (by rw [hC]; exact Finset.card_pos.2 hRne)
        obtain ⟨y0, hy0⟩ := hRne
        obtain ⟨x0, hx0⟩ := hX'ne
        have h1 := hO x0 hx0 y0 hy0
        have h2 := (hEM x0 (hX'M x0 hx0)).2
        have h3 := hM6 y0 (hRM y0 hy0)
        have h4 := hM6 x0 (hEM x0 (hX'M x0 hx0)).1
        have h5 := hM6 xs hxsM
        have h17 : 12 ≤ xs := by omega
        calc 12 * ∏ y ∈ R, y ≤ xs * ∏ y ∈ R, y := Nat.mul_le_mul_right _ h17
          _ ≤ xs * ∏ x ∈ X', x := Nat.mul_le_mul_left _ hRX'
      · have h2R : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X', x := hbounds.2 (by omega)
        calc 12 * ∏ y ∈ R, y ≤ 11 * (2 * ∏ y ∈ R, y) := by omega
          _ ≤ xs * ∏ x ∈ X', x := Nat.mul_le_mul hxs11 h2R
    have hsize : 6 * (2 * ∏ y ∈ R, y) ≤ ∏ x ∈ X ∪ S, x := by
      refine le_trans ?_ hXle
      have := hX12
      omega
    have hsizeR : ∀ y ∈ R, 2 * (∏ y ∈ R, y) * y ≤ 6 * ∏ x ∈ X ∪ S, x := by
      intro y hy
      have hylt := (hEM y (hRE y hy)).2
      have h1 : (∏ y ∈ R, y) * y ≤ ∏ x ∈ X, x := by
        rw [hXprod, mul_comm xs]
        exact Nat.mul_le_mul hRX' (by omega)
      calc 2 * (∏ y ∈ R, y) * y = 2 * ((∏ y ∈ R, y) * y) := by ring
        _ ≤ 2 * ∏ x ∈ X ∪ S, x := Nat.mul_le_mul_left _ (le_trans h1 hXle)
        _ ≤ 6 * ∏ x ∈ X ∪ S, x := Nat.mul_le_mul_right _ (by norm_num)
    have e : 2 * (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V =
        2 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ_E (E := 2) (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V (by norm_num)
      (fun x hx => (Nat.coprime_primes (hWp x hx) Nat.prime_two).2 (by
        rcases Finset.mem_union.1 hx with h | h
        · have := hM6 x (hXM x h); omega
        · have := hS6 x h; omega))
      hV2
      (fun y hy => (Nat.coprime_primes (hMp y (hRM y hy)) Nat.prime_two).2
        (by have := hM6 y (hRM y hy); omega))
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- Even numbers in the class, `2` as a free cofactor: any kernel `T`, provided the product of the
primes outside the kernel is at least `12`. -/
theorem class_even_core (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hTP : T ⊆ P) (hind : ∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1)
    (habs : ∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1) (h12 : 12 ≤ ∏ x ∈ P \ T, x) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * ∏ p ∈ P, p ∣ sigma 1 (m * (2 * ∏ p ∈ P, p)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b (hTP hb)
    omega
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h6σ : 6 ∣ sigma 1 V := by
    rw [hσ]
    have := h6 t0 (hTP ht0)
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
  have h6V : Nat.Coprime 6 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    have := h6 z (hTP hz)
    have h2 : Nat.Coprime z 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
    exact h2.symm
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
    rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
  have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hS, Finset.mem_filter]
  have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hM, Finset.mem_filter]
  have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
  have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
  have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
  have hdisj : Disjoint M S := Finset.disjoint_left.2
    (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2)
  have hK12 : 12 ≤ ∏ x ∈ M ∪ S, x := by
    rw [Finset.prod_union hdisj, mul_comm, hSM, hA]
    exact h12
  have hres := vclass_total_univ_two (V := V) M S hV hVs hcl h6σ h6V hdisj
    (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
    (fun x hx => hAV x (hMA x hx))
    (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
    (fun x hx => hAp x (hSA x hx)) (fun x hx => hA6 x (hSA x hx))
    (fun x hx => hAV x (hSA x hx)) (fun x hx => ((memS x).1 hx).2) hK12
  have e : 2 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = 2 * ∏ x ∈ P, x := by
    rw [← hPAT, ← hSM, ← hVdef]; ring
  rwa [e] at hres

/-- **The even class.**  `n = 2 ∏ P`, the primes of `P` all `≡ 5 (mod 6)`, `q` the largest one.
If the product of the other primes is at least `12` (that is, `P \ {q}` is not `∅`, `{5}` or
`{11}`), then `n` has a witness. -/
theorem class_even_all (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (h12 : 12 ≤ ∏ p ∈ P.erase (P.max' hne), p) :
    ∃ m : ℕ, 0 < m ∧ m + 2 * ∏ p ∈ P, p ∣ sigma 1 (m * (2 * ∏ p ∈ P, p)) := by
  classical
  by_cases hp : ∃ p ∈ P, p ≠ P.max' hne ∧ ¬ p ∣ P.max' hne + 1
  · exact class_even P hP h6 hne hp
  · have hall : ∀ p ∈ P, p ≠ P.max' hne → p ∣ P.max' hne + 1 := by
      intro p hpP hpq
      by_contra h
      exact hp ⟨p, hpP, hpq, h⟩
    have hqP := Finset.max'_mem P hne
    refine class_even_core P {P.max' hne} hP h6 hne (Finset.singleton_subset_iff.2 hqP) ?_ ?_ ?_
    · intro z hz w hw hd
      rw [Finset.mem_singleton.1 hz, Finset.mem_singleton.1 hw] at hd
      have h1 := Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl _)).1 hd)
      have h2 := h6 _ hqP
      omega
    · intro x hx hxT
      exact ⟨P.max' hne, Finset.mem_singleton_self _,
        hall x hx (fun h => hxT (by rw [h]; exact Finset.mem_singleton_self _))⟩
    · rw [Finset.sdiff_singleton_eq_erase]
      exact h12

open PQR in
set_option maxHeartbeats 4000000 in
/-- `vclass_univ` with `L = 4` and divisor options `1, 2, 4`: here `D₀ = σ(K²) σ(V) / 4` keeps the
full power of `3`, so `3` may be a saturated prime of `W`. -/
theorem vclass_univ4 {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (h6V : Nat.Coprime 6 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 4 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 2)
    (hsize : 4 * ∏ y ∈ R, y ≤ ∏ x ∈ W, x)
    (hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize hsizeR ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hWp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ W := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hWp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ W, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod hp (hcl p hp hpV) W hWp hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 4 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_c (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (4 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 4) (c := 6) X R ({1, 2, 4} : Finset ℕ) hRp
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
    cKV (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes (hRp y hy) (hWp x hx)).2 ?_
      intro heq
      exact hRu y hy (by rw [heq]; exact (hxK x hx).trans hWu))
    hRV
    (fun y hy => Nat.coprime_one_right _)
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR6 y hy; omega))
    h6V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) W hWp
      · rw [show (4 : ℕ) = 2 * 2 by norm_num]
        exact ndvd_mul hyp (ndvd_prime hyp Nat.prime_two (by omega))
          (ndvd_prime hyp Nat.prime_two (by omega)))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hWu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 4 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 4 * (1 * P * K * V) ≤ K ^ 2 * V := by
        have : 4 * P ≤ K := by rw [hP]; exact hsize
        calc 4 * (1 * P * K * V) = (4 * P) * (K * V) := by ring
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
      have hPy : P * y ≤ K := by rw [hP]; exact hsizeR y hy
      have h1 : 1 * P * K * V * y ≤ K ^ 2 * V := by
        calc 1 * P * K * V * y = (P * y) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ hPy
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * (P * u) * 4 * 6 = 6 * (sigma 1 (K ^ 2) * sigma 1 V) := by
        rw [hu, ← hP]; ring
      rw [e]
      omega)
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hsat p (hmem p hp hpK) hpX) _) _))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ W.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase W (fun z => z) hx]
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
        exact hRu b hb (by rw [← this]; exact (hxK x hx).trans hWu)
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
        ((hxp.coprime_iff_not_dvd).1 (hWV x hx))))
    (fun x hx => hxK x (hXW hx))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx6 := hX6 x hx
      have hle := Nat.le_of_dvd (by omega) hd
      have hx5 : x = 5 := by
        rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega
      obtain ⟨k, hk⟩ := hd
      rw [hx5] at hk
      rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;> omega)
    (by
      intro x hx y hy y' hy' hlt hd
      have := hXR x hx y' hy'
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
    (by
      intro x hx h hh y hy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      have hx6 := hX6 x hx
      have hy6 := hR6 y hy
      have hlt := hXR x hx y hy
      obtain ⟨k, hk⟩ := hd
      have hk3 : k ≤ 8 := by
        by_contra hcon
        have h4 : x * 9 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        rcases hh with rfl | rfl | rfl <;> omega
      rcases hh with rfl | rfl | rfl <;> interval_cases k <;> omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm

open PQR in
set_option maxHeartbeats 2000000 in
/-- Version of `vclass_total_univ` with `3 ∈ S` a saturated prime, `L = 4`. -/
theorem vclass_total_univ4 {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h9 : 4 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, 4 * x ^ 2 ∣ sigma 1 V) (h2S : 3 ∈ S)
    (hK9 : 4 ≤ ∏ x ∈ M ∪ S, x) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · -- no critical prime
    subst hM0
    obtain ⟨u, hu⟩ := h9
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      obtain ⟨k, hk⟩ := hSs x hx
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) (by rw [← hu, hk]; ring)⟩
    have hWu : (∏ x ∈ S, x) ∣ u :=
      Finset.prod_primes_dvd u (fun x hx => Nat.prime_iff.1 (hSp x hx))
        (fun x hx => dvd_trans (dvd_pow_self x (by norm_num)) (hSu x hx))
    have hres := vclass_univ4 (V := V) (u := u) S (∅ : Finset ℕ) (∅ : Finset ℕ) hV hVs hcl
      (Finset.empty_subset S) hSV (fun y hy => absurd hy (Finset.notMem_empty y)) h6V
      hSp (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu (fun x hx _ => hSu x hx) (fun y hy => absurd hy (Finset.notMem_empty y))
      (by simp)
      (by rw [Finset.prod_empty, mul_one]; rw [Finset.empty_union] at hK9; exact hK9)
      (fun y hy => absurd hy (Finset.notMem_empty y))
    exact hres
  · obtain ⟨xs, hxs⟩ : ∃ xs, xs = M.max' hMne := ⟨_, rfl⟩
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
    have hc9 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 4 := by
      intro x hx hx6
      have c3 : Nat.Coprime x 2 := (Nat.coprime_primes hx Nat.prime_two).2 (by omega)
      rw [show (4 : ℕ) = 2 * 2 by norm_num]
      exact Nat.Coprime.mul_right c3 c3
    have hR9c : Nat.Coprime 4 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc9 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 4 * (∏ y ∈ R, y) ∣ sigma 1 V := hR9c.mul_dvd_of_dvd_of_dvd h9 hRdvd
    have hu' : sigma 1 V = 4 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨4 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hxp := hMp x (hXM x hx)
      have hc : Nat.Coprime x (4 * ∏ y ∈ R, y) :=
        Nat.Coprime.mul_right (hc9 x hxp (hM6 x (hXM x hx)))
          (Nat.Coprime.prod_right (fun y hy =>
            (Nat.coprime_primes hxp (hMp y (hRM y hy))).2
              (by have := hOX x hx y hy; omega)))
      have h1 : x ∣ 4 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hxR : Nat.Coprime x (∏ y ∈ R, y) := Nat.Coprime.prod_right (fun y hy =>
        (Nat.coprime_primes (hSp x hx) (hMp y (hRM y hy))).2
          (fun heq => hRS y hy (by rw [← heq]; exact hx)))
      obtain ⟨k, hk⟩ := hSs x hx
      have h1 : x ^ 2 ∣ (∏ y ∈ R, y) * u :=
        ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) (by rw [← hu', hk]; ring)⟩
      exact (Nat.Coprime.pow_left 2 hxR).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => (hSp x hx).pos)
    have hS2 : 3 ≤ ∏ x ∈ S, x :=
      Nat.le_of_dvd hSpos (Finset.dvd_prod_of_mem (fun z => z) h2S)
    have hXle : ∏ x ∈ X, x ≤ ∏ x ∈ X ∪ S, x := by
      rw [hWX]
      exact Nat.le_mul_of_pos_right _ hSpos
    have hbounds := prod_lower_le (X := X') (R := R) hO
      (fun x hx => (hMp x (hEM x (hX'M x hx)).1).two_le) (fun y hy => (hMp y (hRM y hy)).pos)
    have hRX' : ∏ y ∈ R, y ≤ ∏ x ∈ X', x := hbounds.1 (by omega)
    have hxs5 : 5 ≤ xs := by have := hM6 xs hxsM; omega
    have hX5 : 5 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x := by
      rw [hXprod]; exact Nat.mul_le_mul hxs5 hRX'
    have hsize : 4 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
      rw [hWX]
      calc 4 * ∏ y ∈ R, y ≤ (5 * ∏ y ∈ R, y) * 3 := by omega
        _ ≤ (∏ x ∈ X, x) * ∏ x ∈ S, x := Nat.mul_le_mul hX5 hS2
    have hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
      intro y hy
      refine le_trans ?_ hXle
      rw [hXprod, mul_comm xs]
      have hylt := (hEM y (hRE y hy)).2
      exact Nat.mul_le_mul hRX' (by omega)
    have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ4 (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- **Multiples of `3`.**  `n = 3 ∏ P`, the primes of `P` all `≡ 5 (mod 6)`, `q` the largest one.
If some prime of `P` other than `q` does not divide `q + 1`, then `n` has a witness.
(Then `36 ∣ σ(V)` and `3` is saturated for `L = 4`.) -/
theorem class_three (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hp : ∃ p ∈ P, p ≠ P.max' hne ∧ ¬ p ∣ P.max' hne + 1) :
    ∃ m : ℕ, 0 < m ∧ m + 3 * ∏ p ∈ P, p ∣ sigma 1 (m * (3 * ∏ p ∈ P, p)) := by
  classical
  obtain ⟨T, hTP, hind, habs⟩ := kernel_exists P h6
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b (hTP hb)
    omega
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h6σ : 6 ∣ sigma 1 V := by
    rw [hσ]
    have := h6 t0 (hTP ht0)
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
  have h6V : Nat.Coprime 6 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    have := h6 z (hTP hz)
    have h2 : Nat.Coprime z 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
    exact h2.symm
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  have hgT : P.max' hne ∈ T := by
    by_contra hcon
    obtain ⟨z, hz, hd⟩ := habs _ (Finset.max'_mem P hne) hcon
    have hzle : z ≤ P.max' hne := Finset.le_max' P z (hTP hz)
    have hg6 := h6 _ (Finset.max'_mem P hne)
    have hz6 := h6 z (hTP hz)
    have hle := Nat.le_of_dvd (by omega) hd
    have hcase : z + 1 = P.max' hne ∨ z + 1 = P.max' hne + 1 := by omega
    rcases hcase with h | h
    · omega
    · have hzeq : z = P.max' hne := by omega
      rw [hzeq] at hz
      exact hcon hz
  obtain ⟨p, hpP, hpq, hpd⟩ := hp
  obtain ⟨z, hzT, hzq⟩ : ∃ z ∈ T, z ≠ P.max' hne := by
    by_cases hpT : p ∈ T
    · exact ⟨p, hpT, hpq⟩
    · obtain ⟨z, hz, hd⟩ := habs p hpP hpT
      exact ⟨z, hz, fun h => hpd (by rw [← h]; exact hd)⟩
  have h36 : 36 ∣ sigma 1 V := by
    rw [hσ, ← Finset.mul_prod_erase T (fun w => w + 1) hgT]
    have hq6 := h6 _ (Finset.max'_mem P hne)
    have hz6 := h6 z (hTP hzT)
    have h1 : 6 ∣ P.max' hne + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 6 ∣ ∏ w ∈ T.erase (P.max' hne), (w + 1) :=
      (Nat.dvd_of_mod_eq_zero (by omega) : 6 ∣ z + 1).trans
        (Finset.dvd_prod_of_mem (fun w => w + 1) (Finset.mem_erase.2 ⟨hzq, hzT⟩))
    exact Dvd.dvd.trans (dvd_of_eq (by norm_num : (36 : ℕ) = 6 * 6)) (Nat.mul_dvd_mul h1 h2)
  have h9 : 4 ∣ sigma 1 V := dvd_trans (by norm_num) h36
  have h22 : 3 * 3 ∣ sigma 1 V := dvd_trans (by norm_num) h36
  have hc2V : Nat.Coprime 3 V := Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 6) h6V
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · -- no collision among the other primes: `m = 13 σ(V) - 3 V`
    have hW2 : ∀ x ∈ ({3} : Finset ℕ), x.Prime := fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact Nat.prime_three
    have hcV7 : Nat.Coprime V (sigma 1 (3 ^ 2)) := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpV hps
      have h := not_dvd_sigma_sq_prod hp (hcl p hp hpV) ({3} : Finset ℕ) hW2
      rw [Finset.prod_singleton] at h
      exact h hps
    have hres := saturated_merge (K := 3) (V := V) (by norm_num) hV (by omega) hc2V
      (fun x hx h => by
        have hx2 : x = 3 := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_three).1 h
        rw [hx2]
        exact dvd_mul_of_dvd_right h22 _)
      (Nat.Coprime.mul_right hcV7 hVs)
    rw [← hPAT, hA0, Finset.prod_empty, one_mul, ← hVdef]
    exact hres
  · obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
    have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
      rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
    have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hS, Finset.mem_filter]
    have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
      rw [hM, Finset.mem_filter]
    have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
    have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
    have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
    have h2A : (3 : ℕ) ∉ A := fun h => absurd (hA6 3 h) (by norm_num)
    have h2S' : (3 : ℕ) ∉ S := fun h => h2A (hSA 3 h)
    have hprodS : ∏ x ∈ insert 3 S, x = 3 * ∏ x ∈ S, x := Finset.prod_insert h2S'
    have hdisj : Disjoint M (insert 3 S) := Finset.disjoint_left.2 (fun x hxM hxS => by
      rcases Finset.mem_insert.1 hxS with h | h
      · rw [h] at hxM; exact h2A (hMA 3 hxM)
      · exact ((memM x).1 hxM).2 ((memS x).1 h).2)
    have hK9 : 4 ≤ ∏ x ∈ M ∪ insert 3 S, x := by
      rw [Finset.prod_union hdisj, hprodS]
      obtain ⟨x0, hx0⟩ := hAne
      have h1 : x0 ∣ ∏ x ∈ A, x := Finset.dvd_prod_of_mem (fun z => z) hx0
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hAp x hx).pos)) h1
      have h3 := hA6 x0 hx0
      have h4 : (∏ x ∈ M, x) * (3 * ∏ x ∈ S, x) = 3 * ∏ x ∈ A, x := by rw [← hSM]; ring
      rw [h4]
      omega
    have hres := vclass_total_univ4 (V := V) M (insert 3 S) hV hVs hcl h9 h6V hdisj
      (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
      (fun x hx => hAV x (hMA x hx))
      (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact Nat.prime_three
        · exact hAp x (hSA x h))
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact hc2V
        · exact hAV x (hSA x h))
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact dvd_trans (by norm_num) h36
        · have hx6 := hA6 x (hSA x h)
          have hxp := hAp x (hSA x h)
          have c3 : Nat.Coprime x 2 := (Nat.coprime_primes hxp Nat.prime_two).2 (by omega)
          have c9 : Nat.Coprime x 4 := by
            rw [show (4 : ℕ) = 2 * 2 by norm_num]
            exact Nat.Coprime.mul_right c3 c3
          exact (Nat.Coprime.pow_right 2 c9.symm).mul_dvd_of_dvd_of_dvd h9 ((memS x).1 h).2)
      (Finset.mem_insert_self 3 S) hK9
    have e : (∏ x ∈ M, x) * (∏ x ∈ insert 3 S, x) * V = 3 * ∏ x ∈ P, x := by
      rw [hprodS, ← hPAT, ← hSM, ← hVdef]; ring
    rwa [e] at hres

open PQR in
set_option maxHeartbeats 2000000 in
/-- Version with `3` as a free cofactor: `n = 3 (∏ M) (∏ S) V`, provided `∏ (M ∪ S) ≥ 18`. -/
theorem vclass_total_univ_three {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h6 : 6 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hS6 : ∀ x ∈ S, x % 6 = 5) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, x ^ 2 ∣ sigma 1 V) (hK12 : 18 ≤ ∏ x ∈ M ∪ S, x) :
    ∃ m : ℕ, 0 < m ∧ m + 3 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * (3 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  have hV2 : Nat.Coprime V 3 := (Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 6) h6V).symm
  rcases Nat.lt_or_ge M.card 2 with hsmall | hbig
  · -- at most one critical prime: no switch needed
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ := h6
    have hWp : ∀ x ∈ M ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x h
      · exact hSp x h
    have hW6 : ∀ x ∈ M ∪ S, x % 6 = 5 := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hM6 x h
      · exact hS6 x h
    have hWV : ∀ x ∈ M ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x h
      · exact hSV x h
    have hc6 : ∀ x ∈ M ∪ S, Nat.Coprime x 6 := fun x hx => by
      have hx6 := hW6 x hx
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hWp x hx) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hWp x hx) Nat.prime_three).2 (by omega))
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc6 x (Finset.mem_union_left _ hx)).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := fun x hx =>
      (Nat.Coprime.pow_left 2 (hc6 x (Finset.mem_union_right _ hx))).dvd_of_dvd_mul_left
        (by rw [← hu]; exact hSs x hx)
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
    have hres := vclass_univ_E (E := 3) (V := V) (u := u) (M ∪ S) M (∅ : Finset ℕ) hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y)) h6V
      (by norm_num)
      (fun x hx => (Nat.coprime_primes (hWp x hx) Nat.prime_three).2
        (by have := hW6 x hx; omega))
      hV2 (fun y hy => absurd hy (Finset.notMem_empty y))
      hWp (fun y hy => absurd hy (Finset.notMem_empty y))
      hM6 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega)
      (by rw [Finset.prod_empty]; omega)
      (fun y hy => absurd hy (Finset.notMem_empty y))
    have e : 3 * (∏ y ∈ (∅ : Finset ℕ), y) * (∏ x ∈ M ∪ S, x) * V =
        3 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [Finset.prod_empty, hW]; ring
    rwa [e] at hres
  · -- two or more critical prime: the universal switch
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
    have hc6 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 6 := by
      intro x hx hx6
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes hx Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes hx Nat.prime_three).2 (by omega))
    have hR6c : Nat.Coprime 6 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc6 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 6 * (∏ y ∈ R, y) ∣ sigma 1 V := hR6c.mul_dvd_of_dvd_of_dvd h6 hRdvd
    have hu' : sigma 1 V = 6 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨6 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 6 = 5 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (6 * ∏ y ∈ R, y) := by
      intro x hx hx6 hxR
      exact Nat.Coprime.mul_right (hc6 x hx hx6)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM6 x (hXM x hx))
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hc := hcop x (hSp x hx) (hS6 x hx)
        (fun y hy heq => hRS y hy (by rw [← heq]; exact hx))
      have h1 : x ^ 2 ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hSs x hx
      exact (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hEne : (M.erase xs).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hxsM]; omega)
    have hxs11 : 11 ≤ xs := by
      obtain ⟨w, hw⟩ := hEne
      have h1 := hEM w hw
      have h2 := hM6 w h1.1
      have h3 := hM6 xs hxsM
      omega
    have hX12 : 18 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x := by
      rw [hXprod]
      rcases hC with hC | hC
      · have hRne : R.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hR0
          have hX0 : X' = ∅ := Finset.card_eq_zero.1 (by rw [hC, hR0, Finset.card_empty])
          rw [← hU, hX0, hR0, Finset.empty_union] at hEne
          exact Finset.not_nonempty_empty hEne
        have hX'ne : X'.Nonempty := Finset.card_pos.1 (by rw [hC]; exact Finset.card_pos.2 hRne)
        obtain ⟨y0, hy0⟩ := hRne
        obtain ⟨x0, hx0⟩ := hX'ne
        have h1 := hO x0 hx0 y0 hy0
        have h2 := (hEM x0 (hX'M x0 hx0)).2
        have h3 := hM6 y0 (hRM y0 hy0)
        have h4 := hM6 x0 (hEM x0 (hX'M x0 hx0)).1
        have h5 := hM6 xs hxsM
        by_cases h18 : 18 ≤ xs
        · calc 18 * ∏ y ∈ R, y ≤ xs * ∏ y ∈ R, y := Nat.mul_le_mul_right _ h18
            _ ≤ xs * ∏ x ∈ X', x := Nat.mul_le_mul_left _ hRX'
        · -- `xs = 17`, so `R = {5}` and `11 ∈ X'`
          have hR5 : ∀ y ∈ R, y = 5 := by
            intro y hy
            have a := hO x0 hx0 y hy
            have c := hM6 y (hRM y hy)
            omega
          have h5R : (5 : ℕ) ∈ R := by
            have h := hR5 y0 hy0
            rw [h] at hy0
            exact hy0
          have hReq : R = {5} := Finset.eq_singleton_iff_unique_mem.2 ⟨h5R, hR5⟩
          have h11 : 11 ≤ ∏ x ∈ X', x := by
            have hd : x0 ∣ ∏ x ∈ X', x := Finset.dvd_prod_of_mem (fun z => z) hx0
            have hle := Nat.le_of_dvd (Finset.prod_pos (fun x hx =>
              (hMp x (hEM x (hX'M x hx)).1).pos)) hd
            omega
          rw [hReq, Finset.prod_singleton]
          calc 18 * 5 ≤ 17 * 11 := by norm_num
            _ ≤ xs * ∏ x ∈ X', x := Nat.mul_le_mul (by omega) h11
      · have h2R : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X', x := hbounds.2 (by omega)
        calc 18 * ∏ y ∈ R, y ≤ 11 * (2 * ∏ y ∈ R, y) := by omega
          _ ≤ xs * ∏ x ∈ X', x := Nat.mul_le_mul hxs11 h2R
    have hsize : 6 * (3 * ∏ y ∈ R, y) ≤ ∏ x ∈ X ∪ S, x := by
      refine le_trans ?_ hXle
      have := hX12
      omega
    have hsizeR : ∀ y ∈ R, 3 * (∏ y ∈ R, y) * y ≤ 6 * ∏ x ∈ X ∪ S, x := by
      intro y hy
      have hylt := (hEM y (hRE y hy)).2
      have h1 : (∏ y ∈ R, y) * y ≤ ∏ x ∈ X, x := by
        rw [hXprod, mul_comm xs]
        exact Nat.mul_le_mul hRX' (by omega)
      calc 3 * (∏ y ∈ R, y) * y = 3 * ((∏ y ∈ R, y) * y) := by ring
        _ ≤ 3 * ∏ x ∈ X ∪ S, x := Nat.mul_le_mul_left _ (le_trans h1 hXle)
        _ ≤ 6 * ∏ x ∈ X ∪ S, x := Nat.mul_le_mul_right _ (by norm_num)
    have e : 3 * (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V =
        3 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ_E (E := 3) (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V (by norm_num)
      (fun x hx => (Nat.coprime_primes (hWp x hx) Nat.prime_three).2 (by
        rcases Finset.mem_union.1 hx with h | h
        · have := hM6 x (hXM x h); omega
        · have := hS6 x h; omega))
      hV2
      (fun y hy => (Nat.coprime_primes (hMp y (hRM y hy)) Nat.prime_three).2
        (by have := hM6 y (hRM y hy); omega))
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- Multiples of `3`, with `3` as a free cofactor: any kernel `T`, provided the product of the
primes outside the kernel is at least `18`. -/
theorem class_three_core (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hTP : T ⊆ P) (hind : ∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1)
    (habs : ∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1) (h12 : 18 ≤ ∏ x ∈ P \ T, x) :
    ∃ m : ℕ, 0 < m ∧ m + 3 * ∏ p ∈ P, p ∣ sigma 1 (m * (3 * ∏ p ∈ P, p)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b (hTP hb)
    omega
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h6σ : 6 ∣ sigma 1 V := by
    rw [hσ]
    have := h6 t0 (hTP ht0)
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
  have h6V : Nat.Coprime 6 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    have := h6 z (hTP hz)
    have h2 : Nat.Coprime z 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
    exact h2.symm
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
    rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
  have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hS, Finset.mem_filter]
  have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hM, Finset.mem_filter]
  have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
  have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
  have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
  have hdisj : Disjoint M S := Finset.disjoint_left.2
    (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2)
  have hK12 : 18 ≤ ∏ x ∈ M ∪ S, x := by
    rw [Finset.prod_union hdisj, mul_comm, hSM, hA]
    exact h12
  have hres := vclass_total_univ_three (V := V) M S hV hVs hcl h6σ h6V hdisj
    (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
    (fun x hx => hAV x (hMA x hx))
    (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
    (fun x hx => hAp x (hSA x hx)) (fun x hx => hA6 x (hSA x hx))
    (fun x hx => hAV x (hSA x hx)) (fun x hx => ((memS x).1 hx).2) hK12
  have e : 3 * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = 3 * ∏ x ∈ P, x := by
    rw [← hPAT, ← hSM, ← hVdef]; ring
  rwa [e] at hres

/-- **Multiples of `3`.**  `n = 3 ∏ P`, the primes of `P` all `≡ 5 (mod 6)`, `q` the largest one.
If the product of the other primes is at least `18` (that is, `P \ {q}` is not `∅`, `{5}`,
`{11}` or `{17}`), then `n` has a witness. -/
theorem class_three_all (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (h12 : 18 ≤ ∏ p ∈ P.erase (P.max' hne), p) :
    ∃ m : ℕ, 0 < m ∧ m + 3 * ∏ p ∈ P, p ∣ sigma 1 (m * (3 * ∏ p ∈ P, p)) := by
  classical
  by_cases hp : ∃ p ∈ P, p ≠ P.max' hne ∧ ¬ p ∣ P.max' hne + 1
  · exact class_three P hP h6 hne hp
  · have hall : ∀ p ∈ P, p ≠ P.max' hne → p ∣ P.max' hne + 1 := by
      intro p hpP hpq
      by_contra h
      exact hp ⟨p, hpP, hpq, h⟩
    have hqP := Finset.max'_mem P hne
    refine class_three_core P {P.max' hne} hP h6 hne (Finset.singleton_subset_iff.2 hqP) ?_ ?_ ?_
    · intro z hz w hw hd
      rw [Finset.mem_singleton.1 hz, Finset.mem_singleton.1 hw] at hd
      have h1 := Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl _)).1 hd)
      have h2 := h6 _ hqP
      omega
    · intro x hx hxT
      exact ⟨P.max' hne, Finset.mem_singleton_self _,
        hall x hx (fun h => hxT (by rw [h]; exact Finset.mem_singleton_self _))⟩
    · rw [Finset.sdiff_singleton_eq_erase]
      exact h12

open PQR in
set_option maxHeartbeats 2000000 in
/-- Version with a free cofactor `E ≤ 6` coprime to everything: `n = E (∏ M) (∏ S) V`, provided
`∏ (M ∪ S) ≥ 6 E` and every critical prime is `≥ 6 E`. -/
theorem vclass_total_univ_cof {E V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h6 : 6 ∣ sigma 1 V)
    (h6V : Nat.Coprime 6 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hS6 : ∀ x ∈ S, x % 6 = 5) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, x ^ 2 ∣ sigma 1 V) (hK12 : 6 * E ≤ ∏ x ∈ M ∪ S, x) (hE0 : 0 < E) (hE6 : E ≤ 6) (hEV : Nat.Coprime V E)
    (hME : ∀ x ∈ M, Nat.Coprime x E) (hSE : ∀ x ∈ S, Nat.Coprime x E)
    (hbigM : ∀ x ∈ M, 6 * E ≤ x) :
    ∃ m : ℕ, 0 < m ∧ m + E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * (E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  have hV2 : Nat.Coprime V E := hEV
  rcases Nat.lt_or_ge M.card 2 with hsmall | hbig
  · -- at most one critical prime: no switch needed
    have hW : ∏ x ∈ M ∪ S, x = (∏ x ∈ M, x) * ∏ x ∈ S, x := Finset.prod_union hMS
    obtain ⟨u, hu⟩ := h6
    have hWp : ∀ x ∈ M ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x h
      · exact hSp x h
    have hW6 : ∀ x ∈ M ∪ S, x % 6 = 5 := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hM6 x h
      · exact hS6 x h
    have hWV : ∀ x ∈ M ∪ S, Nat.Coprime x V := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMV x h
      · exact hSV x h
    have hc6 : ∀ x ∈ M ∪ S, Nat.Coprime x 6 := fun x hx => by
      have hx6 := hW6 x hx
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hWp x hx) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hWp x hx) Nat.prime_three).2 (by omega))
    have hMu : ∀ x ∈ M, x ∣ u := fun x hx =>
      (hc6 x (Finset.mem_union_left _ hx)).dvd_of_dvd_mul_left (by rw [← hu]; exact hM1 x hx)
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := fun x hx =>
      (Nat.Coprime.pow_left 2 (hc6 x (Finset.mem_union_right _ hx))).dvd_of_dvd_mul_left
        (by rw [← hu]; exact hSs x hx)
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
    have hres := vclass_univ_E (E := E) (V := V) (u := u) (M ∪ S) M (∅ : Finset ℕ) hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => absurd hy (Finset.notMem_empty y)) h6V
      hE0
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · exact hME x h
        · exact hSE x h)
      hV2 (fun y hy => absurd hy (Finset.notMem_empty y))
      hWp (fun y hy => absurd hy (Finset.notMem_empty y))
      hM6 (fun y hy => absurd hy (Finset.notMem_empty y))
      (fun x hx y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.prod_empty, one_mul]; exact hu)
      hWu hsat (fun y hy => absurd hy (Finset.notMem_empty y))
      (by rw [Finset.card_empty]; omega)
      (by rw [Finset.prod_empty]; omega)
      (fun y hy => absurd hy (Finset.notMem_empty y))
    have e : E * (∏ y ∈ (∅ : Finset ℕ), y) * (∏ x ∈ M ∪ S, x) * V =
        E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [Finset.prod_empty, hW]; ring
    rwa [e] at hres
  · -- two or more critical prime: the universal switch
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
    have hc6 : ∀ x : ℕ, x.Prime → x % 6 = 5 → Nat.Coprime x 6 := by
      intro x hx hx6
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes hx Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes hx Nat.prime_three).2 (by omega))
    have hR6c : Nat.Coprime 6 (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy => (hc6 y (hMp y (hRM y hy)) (hM6 y (hRM y hy))).symm)
    obtain ⟨u, hu⟩ : 6 * (∏ y ∈ R, y) ∣ sigma 1 V := hR6c.mul_dvd_of_dvd_of_dvd h6 hRdvd
    have hu' : sigma 1 V = 6 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
    have hRu : ∀ y ∈ R, ¬ y ∣ u := by
      intro y hy hd
      apply hM2 y (hRM y hy)
      rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨6 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
    have hcop : ∀ x : ℕ, x.Prime → x % 6 = 5 → (∀ y ∈ R, x ≠ y) →
        Nat.Coprime x (6 * ∏ y ∈ R, y) := by
      intro x hx hx6 hxR
      exact Nat.Coprime.mul_right (hc6 x hx hx6)
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
    have hXu : ∀ x ∈ X, x ∣ u := by
      intro x hx
      have hc := hcop x (hMp x (hXM x hx)) (hM6 x (hXM x hx))
        (fun y hy => by have := hOX x hx y hy; omega)
      have h1 : x ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
      exact hc.dvd_of_dvd_mul_left h1
    have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
      intro x hx
      have hc := hcop x (hSp x hx) (hS6 x hx)
        (fun y hy heq => hRS y hy (by rw [← heq]; exact hx))
      have h1 : x ^ 2 ∣ 6 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hSs x hx
      exact (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left h1
    have hWp : ∀ x ∈ X ∪ S, x.Prime := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hMp x (hXM x h)
      · exact hSp x h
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
    have hEne : (M.erase xs).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hxsM]; omega)
    have hxs11 : 11 ≤ xs := by
      obtain ⟨w, hw⟩ := hEne
      have h1 := hEM w hw
      have h2 := hM6 w h1.1
      have h3 := hM6 xs hxsM
      omega
    have hX12 : 6 * E * ∏ y ∈ R, y ≤ ∏ x ∈ X, x := by
      rw [hXprod]
      calc 6 * E * ∏ y ∈ R, y ≤ xs * ∏ y ∈ R, y := Nat.mul_le_mul_right _ (hbigM xs hxsM)
        _ ≤ xs * ∏ x ∈ X', x := Nat.mul_le_mul_left _ hRX'
    have hsize : 6 * (E * ∏ y ∈ R, y) ≤ ∏ x ∈ X ∪ S, x := by
      refine le_trans ?_ hXle
      rw [← mul_assoc]
      exact hX12
    have hsizeR : ∀ y ∈ R, E * (∏ y ∈ R, y) * y ≤ 6 * ∏ x ∈ X ∪ S, x := by
      intro y hy
      have hylt := (hEM y (hRE y hy)).2
      have h1 : (∏ y ∈ R, y) * y ≤ ∏ x ∈ X, x := by
        rw [hXprod, mul_comm xs]
        exact Nat.mul_le_mul hRX' (by omega)
      calc E * (∏ y ∈ R, y) * y = E * ((∏ y ∈ R, y) * y) := by ring
        _ ≤ E * ∏ x ∈ X ∪ S, x := Nat.mul_le_mul_left _ (le_trans h1 hXle)
        _ ≤ 6 * ∏ x ∈ X ∪ S, x := Nat.mul_le_mul_right _ hE6
    have e : E * (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V =
        E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
      rw [hWX, hprod]; ring
    have := vclass_univ_E (E := E) (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h6V hE0
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · exact hME x (hXM x h)
        · exact hSE x h)
      hV2
      (fun y hy => hME y (hRM y hy))
      hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hOX hu'
      hWu hsat hRu hXcard hsize hsizeR
    rwa [e] at this

/-- A free cofactor `E ≤ 6` coprime to the primes of `P`: any kernel `T` with `P \ T` nonempty,
provided every prime outside the kernel is `≥ 6 E`. -/
theorem class_cof_core (E : ℕ) (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hne : P.Nonempty) (hTP : T ⊆ P) (hind : ∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1)
    (habs : ∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1) (hE0 : 0 < E) (hE6 : E ≤ 6)
    (hEP : ∀ p ∈ P, Nat.Coprime p E) (hbig : ∀ x ∈ P, x ∉ T → 6 * E ≤ x)
    (hAne : (P \ T).Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + E * ∏ p ∈ P, p ∣ sigma 1 (m * (E * ∏ p ∈ P, p)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = P \ T := ⟨_, rfl⟩
  have memA : ∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ T := fun x => by rw [hA, Finset.mem_sdiff]
  have hPAT : (∏ x ∈ A, x) * ∏ x ∈ T, x = ∏ x ∈ P, x := by
    rw [hA]; exact Finset.prod_sdiff hTP
  have hTp : ∀ z ∈ T, z.Prime := fun z hz => hP z (hTP hz)
  have hAp : ∀ x ∈ A, x.Prime := fun x hx => hP x ((memA x).1 hx).1
  obtain ⟨V, hVdef⟩ : ∃ V, V = ∏ z ∈ T, z := ⟨_, rfl⟩
  have hσ : sigma 1 V = ∏ z ∈ T, (z + 1) := by rw [hVdef]; exact sigma_prod_primes T hTp
  have hV : 0 < V := by rw [hVdef]; exact Finset.prod_pos (fun z hz => (hTp z hz).pos)
  have hVs : Nat.Coprime V (sigma 1 V) := by
    rw [hσ, hVdef]
    refine Nat.Coprime.prod_left (fun z hz => Nat.Coprime.prod_right (fun w hw => ?_))
    exact ((hTp z hz).coprime_iff_not_dvd).2 (hind z hz w hw)
  have hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2 := by
    intro p hp hpV
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    have := h6 b (hTP hb)
    omega
  have hTne : T.Nonempty := by
    obtain ⟨p0, hp0⟩ := hne
    by_cases h : p0 ∈ T
    · exact ⟨p0, h⟩
    · obtain ⟨z, hz, _⟩ := habs p0 hp0 h
      exact ⟨z, hz⟩
  obtain ⟨t0, ht0⟩ := hTne
  have h6σ : 6 ∣ sigma 1 V := by
    rw [hσ]
    have := h6 t0 (hTP ht0)
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) ht0)
  have h6V : Nat.Coprime 6 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    have := h6 z (hTP hz)
    have h2 : Nat.Coprime z 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right ((Nat.coprime_primes (hTp z hz) Nat.prime_two).2 (by omega))
        ((Nat.coprime_primes (hTp z hz) Nat.prime_three).2 (by omega))
    exact h2.symm
  have hV1 : 1 < V := by
    have h1 : t0 ∣ V := by rw [hVdef]; exact Finset.dvd_prod_of_mem (fun z => z) ht0
    have h2' := Nat.le_of_dvd hV h1
    have := (hTp t0 ht0).two_le
    omega
  have hAσ : ∀ x ∈ A, x ∣ sigma 1 V := by
    intro x hx
    obtain ⟨hxP, hxT⟩ := (memA x).1 hx
    obtain ⟨z, hz, hd⟩ := habs x hxP hxT
    rw [hσ]
    exact hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hz)
  have hAV : ∀ x ∈ A, Nat.Coprime x V := by
    intro x hx
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    refine (Nat.coprime_primes (hAp x hx) (hTp z hz)).2 ?_
    intro heq
    rw [heq] at hx
    exact ((memA z).1 hx).2 hz
  obtain ⟨S, hS⟩ : ∃ S, S = A.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = A.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  have hSM : (∏ x ∈ S, x) * ∏ x ∈ M, x = ∏ x ∈ A, x := by
    rw [hS, hM]; exact Finset.prod_filter_mul_prod_filter_not A _ _
  have memS : ∀ x, x ∈ S ↔ x ∈ A ∧ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hS, Finset.mem_filter]
  have memM : ∀ x, x ∈ M ↔ x ∈ A ∧ ¬ x ^ 2 ∣ sigma 1 V := fun x => by
    rw [hM, Finset.mem_filter]
  have hMA : ∀ x ∈ M, x ∈ A := fun x hx => ((memM x).1 hx).1
  have hSA : ∀ x ∈ S, x ∈ A := fun x hx => ((memS x).1 hx).1
  have hA6 : ∀ x ∈ A, x % 6 = 5 := fun x hx => h6 x ((memA x).1 hx).1
  have hdisj : Disjoint M S := Finset.disjoint_left.2
    (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2)
  have hK12 : 6 * E ≤ ∏ x ∈ M ∪ S, x := by
    rw [Finset.prod_union hdisj, mul_comm (∏ x ∈ M, x), hSM]
    obtain ⟨x0, hx0⟩ := hAne
    rw [← hA] at hx0
    have hd : x0 ∣ ∏ x ∈ A, x := Finset.dvd_prod_of_mem (fun z => z) hx0
    have hle := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hAp x hx).pos)) hd
    have hb := hbig x0 ((memA x0).1 hx0).1 ((memA x0).1 hx0).2
    omega
  have hEV : Nat.Coprime V E := by
    rw [hVdef]
    exact Nat.Coprime.prod_left (fun z hz => hEP z (hTP hz))
  have hres := vclass_total_univ_cof (E := E) (V := V) M S hV hVs hcl h6σ h6V hdisj
    (fun x hx => hAp x (hMA x hx)) (fun x hx => hA6 x (hMA x hx))
    (fun x hx => hAV x (hMA x hx))
    (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
    (fun x hx => hAp x (hSA x hx)) (fun x hx => hA6 x (hSA x hx))
    (fun x hx => hAV x (hSA x hx)) (fun x hx => ((memS x).1 hx).2) hK12 hE0 hE6 hEV
    (fun x hx => hEP x ((memA x).1 (hMA x hx)).1) (fun x hx => hEP x ((memA x).1 (hSA x hx)).1)
    (fun x hx => hbig x ((memA x).1 (hMA x hx)).1 ((memA x).1 (hMA x hx)).2)
  have e : E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = E * ∏ x ∈ P, x := by
    rw [← hPAT, ← hSM, ← hVdef]; ring
  rwa [e] at hres

/-- **A free cofactor.**  `n = E ∏ P` with `1 ≤ E ≤ 6` coprime to the primes of `P` (so `E = 4` and
`E = 6` are allowed), the primes of `P` all `≡ 5 (mod 6)` and `≥ 6 E`, and `P` not independent for
the collision relation (some `x ∣ y + 1` inside `P`).  Then `n` has a witness. -/
theorem class_cofactor (E : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h6 : ∀ p ∈ P, p % 6 = 5)
    (hE0 : 0 < E) (hE6 : E ≤ 6) (hEP : ∀ p ∈ P, Nat.Coprime p E) (hbig : ∀ x ∈ P, 6 * E ≤ x)
    (hdep : ∃ x ∈ P, ∃ y ∈ P, x ∣ y + 1) :
    ∃ m : ℕ, 0 < m ∧ m + E * ∏ p ∈ P, p ∣ sigma 1 (m * (E * ∏ p ∈ P, p)) := by
  classical
  obtain ⟨T, hTP, hind, habs⟩ := kernel_exists P h6
  obtain ⟨x, hx, y, hy, hxy⟩ := hdep
  refine class_cof_core E P T hP h6 ⟨x, hx⟩ hTP hind habs hE0 hE6 hEP (fun z hz _ => hbig z hz) ?_
  by_cases hxT : x ∈ T
  · by_cases hyT : y ∈ T
    · exact absurd hxy (hind x hxT y hyT)
    · exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyT⟩⟩
  · exact ⟨x, Finset.mem_sdiff.2 ⟨hx, hxT⟩⟩

end A248008

#print axioms A248008.switch_merge_c
#print axioms A248008.vclass_univ
#print axioms A248008.kernel_exists
#print axioms A248008.vclass_total_univ
#print axioms A248008.class_all
#print axioms A248008.class_all_nat
#print axioms A248008.vclass_univ_E
#print axioms A248008.class_all_sat
#print axioms A248008.class_two_mul
#print axioms A248008.vclass_univ9
#print axioms A248008.vclass_total_univ9
#print axioms A248008.class_even
#print axioms A248008.vclass_total_univ_two
#print axioms A248008.class_even_core
#print axioms A248008.class_even_all
#print axioms A248008.vclass_univ4
#print axioms A248008.vclass_total_univ4
#print axioms A248008.class_three
#print axioms A248008.vclass_total_univ_three
#print axioms A248008.class_three_core
#print axioms A248008.class_three_all
#print axioms A248008.vclass_total_univ_cof
#print axioms A248008.class_cof_core
#print axioms A248008.class_cofactor
