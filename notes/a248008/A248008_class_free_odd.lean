import ClassFree

/-!
# A248008: squarefree `n`, the switch with `L = 2`

Companion of `ClassFree`.  There `L = 4` (divisor options `1, 2, 4`) needed `4 ∣ σ(V)` and
critical primes `≥ 5`.  Here `L = 2`, options `1, 2`, switch factor `c = 2`: one option fewer, so
the number of critical primes has to be odd (`|X| = |R| + 1` with `X` the upper half), but
* `σ(V)` only has to be even (always true), and
* `3` may be a critical or a switched prime: `x ∤ 2 - 1`, and `x ∤ 4 - h y` for `h ∈ {1, 2}`,
  `y < x` odd.

`class_free_kernel_odd`: `P` a set of primes, `T` a kernel of the collision graph, `2 ∉ T`;
if `2 ∈ P` then `8 ∣ σ(V)`; the number of critical primes (`x ∈ P ∖ T`, `x² ∤ σ(V)`) is odd;
no kernel or critical prime of `P` divides `x² + x + 1` for another prime `x ∈ P ∖ T`.  Then
`n = E ∏ P` has a witness, for any cofactor `E` coprime to `P` with `E ≤ Π` and `2 E ≤ x Π`
(`Π` the product of the saturated primes, `x` some critical prime).
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
/-- The universal switch with `L = 2`, `c = 2`, divisor options `1, 2`.  Needs
`|X| ≤ |R| + 1`; the primes may be any odd primes (`3` included). -/
theorem fclass_univ2 {E V u : ℕ} (W X R : Finset ℕ) (hE0 : 0 < E) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ W, ¬ p ∣ x ^ 2 + x + 1)
    (hRW : ∀ y ∈ R, ∀ x ∈ W, ¬ y ∣ x ^ 2 + x + 1)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hWE : ∀ x ∈ W, Nat.Coprime x E) (hRE : ∀ y ∈ R, Nat.Coprime y E) (hVE : Nat.Coprime V E)
    (h2V : Nat.Coprime 2 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX5 : ∀ x ∈ X, x % 2 = 1 ∧ 3 ≤ x) (hR5 : ∀ y ∈ R, y % 2 = 1 ∧ 3 ≤ y)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 1)
    (hsize : 2 * (E * ∏ y ∈ R, y) ≤ ∏ x ∈ W, x)
    (hsizeR : ∀ y ∈ R, E * (∏ y ∈ R, y) * y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧ m + E * (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣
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
    exact not_dvd_sigma_sq_prod_of hp W hWp (hVW p hp hpV) hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 2 * (E * P) ≤ K := by rw [hP]; exact hsize
      have hEP : 1 ≤ E * P := Nat.mul_pos hE0 hPpos
      omega
    exact lt_sigma (by nlinarith)
  have cKE : Nat.Coprime K E := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hWE x hx)
  have hres := switch_merge_c (E := E) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (2 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 2) (c := 2) X R ({1, 2} : Finset ℕ) hRp
    (fun x hx => hWp x (hXW hx))
    (by rw [show ({1, 2} : Finset ℕ).card = 2 by decide]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> norm_num)
    (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> norm_num)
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
    (fun y hy => Nat.dvd_of_mod_eq_zero (by have := hR5 y hy; omega))
    h2V
    (by
      intro y hy
      have hyp := hRp y hy
      have h5 := hR5 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod_of hyp W hWp (hRW y hy)
      · intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega)
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hWu.mul_left P |>.mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (P * u) * 2 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 2 * (E * P * K * V) ≤ K ^ 2 * V := by
        have : 2 * (E * P) ≤ K := by rw [hP]; exact hsize
        calc 2 * (E * P * K * V) = (2 * (E * P)) * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = 2 * (sigma 1 (K ^ 2) * (P * u)) := by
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
      have e : sigma 1 (K ^ 2) * (P * u) * 2 * 2 = 2 * (sigma 1 (K ^ 2) * sigma 1 V) := by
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
          x * (E * (∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp
        (ndvd_mul hxp ((hxp.coprime_iff_not_dvd).1 (hWE x hx)) hxP) hxK')
        ((hxp.coprime_iff_not_dvd).1 (hWV x hx))))
    (fun x hx => hxK x (hXW hx))
    (by
      intro x hx h hh h' hh' hlt hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'
      have hx5 := hX5 x hx
      have hle := Nat.le_of_dvd (by omega) hd
      rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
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
        rcases hh with rfl | rfl <;> omega
      rcases hh with rfl | rfl <;> interval_cases k <;> omega)
  exact hres

open PQR in
set_option maxHeartbeats 2000000 in
/-- `n = (∏ M) (∏ S) V`: an odd number of critical primes `M` (odd primes, `3` allowed),
saturated primes `S` (any primes with `2 x² ∣ σ(V)`), `σ(V)` even. -/
theorem fclass_total2 {E V : ℕ} (M S : Finset ℕ) (hE0 : 0 < E) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (h2 : 2 ∣ sigma 1 V) (h2V : Nat.Coprime 2 V)
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1)
    (hMW : ∀ y ∈ M, ∀ x ∈ M ∪ S, ¬ y ∣ x ^ 2 + x + 1)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM3 : ∀ x ∈ M, x % 2 = 1 ∧ 3 ≤ x) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hS2 : ∀ x ∈ S, 2 * x ^ 2 ∣ sigma 1 V) (hodd : M.card % 2 = 1)
    (hVE : Nat.Coprime V E) (hME : ∀ x ∈ M, Nat.Coprime x E) (hSE : ∀ x ∈ S, Nat.Coprime x E)
    (hE1 : E ≤ ∏ x ∈ S, x) (hE2 : ∃ x ∈ M, 2 * E ≤ x * ∏ x ∈ S, x) :
    ∃ m : ℕ, 0 < m ∧ m + E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * (E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
  obtain ⟨x0, hx0M, hx0⟩ := hE2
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
  have hcardE : (M.erase xs).card = M.card - 1 := Finset.card_erase_of_mem hxsM
  have hcardU : (X' ∪ R).card = X'.card + R.card := Finset.card_union_of_disjoint hD
  rw [hU] at hcardU
  have hX'R : X'.card = R.card := by omega
  have hXcard : X.card ≤ R.card + 1 := by
    rw [hXdef, Finset.card_insert_of_notMem hxsX']
    omega
  have hXS : Disjoint X S := Finset.disjoint_of_subset_left (fun x hx => hXM x hx) hMS
  have hRS : ∀ y ∈ R, y ∉ S := fun y hy hyS => Finset.disjoint_left.1 hMS (hRM y hy) hyS
  have hWX : ∏ x ∈ X ∪ S, x = (∏ x ∈ X, x) * ∏ x ∈ S, x := Finset.prod_union hXS
  have hRdvd : (∏ y ∈ R, y) ∣ sigma 1 V :=
    Finset.prod_primes_dvd (sigma 1 V) (fun y hy => Nat.prime_iff.1 (hMp y (hRM y hy)))
      (fun y hy => hM1 y (hRM y hy))
  have hc2 : ∀ x ∈ M, Nat.Coprime x 2 := fun x hx =>
    (Nat.coprime_primes (hMp x hx) Nat.prime_two).2 (by have := hM3 x hx; omega)
  have hR2c : Nat.Coprime 2 (∏ y ∈ R, y) :=
    Nat.Coprime.prod_right (fun y hy => (hc2 y (hRM y hy)).symm)
  obtain ⟨u, hu⟩ : 2 * (∏ y ∈ R, y) ∣ sigma 1 V := hR2c.mul_dvd_of_dvd_of_dvd h2 hRdvd
  have hu' : sigma 1 V = 2 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
  have hRu : ∀ y ∈ R, ¬ y ∣ u := by
    intro y hy hd
    apply hM2 y (hRM y hy)
    rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
    obtain ⟨v, hv⟩ := hd
    exact ⟨2 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
  have hXu : ∀ x ∈ X, x ∣ u := by
    intro x hx
    have hc : Nat.Coprime x (2 * ∏ y ∈ R, y) :=
      Nat.Coprime.mul_right (hc2 x (hXM x hx))
        (Nat.Coprime.prod_right (fun y hy =>
          (Nat.coprime_primes (hMp x (hXM x hx)) (hMp y (hRM y hy))).2
            (by have := hOX x hx y hy; omega)))
    have h1 : x ∣ 2 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
    exact hc.dvd_of_dvd_mul_left h1
  have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
    intro x hx
    have hc : Nat.Coprime x (∏ y ∈ R, y) :=
      Nat.Coprime.prod_right (fun y hy =>
        (Nat.coprime_primes (hSp x hx) (hMp y (hRM y hy))).2
          (fun heq => hRS y hy (by rw [← heq]; exact hx)))
    have h1 : 2 * x ^ 2 ∣ 2 * ((∏ y ∈ R, y) * u) := by rw [← hu']; exact hS2 x hx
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
  have h2E : 2 * E ≤ xs * ∏ x ∈ S, x := le_trans hx0 (Nat.mul_le_mul_right _ hx0le)
  have hsize : 2 * (E * ∏ y ∈ R, y) ≤ ∏ x ∈ X ∪ S, x := by
    rw [hWX, hXprod]
    calc 2 * (E * ∏ y ∈ R, y) = (2 * E) * ∏ y ∈ R, y := by ring
      _ ≤ (xs * ∏ x ∈ S, x) * ∏ x ∈ X', x := Nat.mul_le_mul h2E hRX'
      _ = xs * (∏ x ∈ X', x) * ∏ x ∈ S, x := by ring
  have hsizeR : ∀ y ∈ R, E * (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
    intro y hy
    rw [hWX, hXprod]
    have hylt := (hEM y (hRE y hy)).2
    calc E * (∏ y ∈ R, y) * y = E * ((∏ y ∈ R, y) * y) := by ring
      _ ≤ (∏ x ∈ S, x) * ((∏ x ∈ X', x) * xs) :=
          Nat.mul_le_mul hE1 (Nat.mul_le_mul hRX' (le_of_lt hylt))
      _ = xs * (∏ x ∈ X', x) * ∏ x ∈ S, x := by ring
  have e : E * (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V =
      E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
    rw [hWX, hprod]; ring
  have := fclass_univ2 (E := E) (V := V) (u := u) (X ∪ S) X R hE0 hV hVs
    (fun p hp hpV x hx => hVW p hp hpV x (hWsub x hx))
    (fun y hy x hx => hMW y (hRM y hy) x (hWsub x hx))
    Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy))
    hWE (fun y hy => hME y (hRM y hy)) hVE h2V
    hWp (fun y hy => hMp y (hRM y hy))
    (fun x hx => hM3 x (hXM x hx)) (fun y hy => hM3 y (hRM y hy)) hOX hu'
    hWu hsat hRu hXcard hsize hsizeR
  rwa [e] at this

/-- **General form, odd number of critical primes.**  `n = E (∏ Q) V`, pairwise coprime: `V`
odd with `σ(V)` even and `gcd(V, σ(V)) = 1` (prime powers allowed), `Q` a set of primes dividing
`σ(V)`, `E ≥ 1` free.  Assume `8 ∣ σ(V)` if `2 ∈ Q`; the number of critical primes (`x ∈ Q`,
`x² ∤ σ(V)`) is odd; no prime of `V` and no critical prime divides `x² + x + 1` for another
`x ∈ Q`; `E ≤ Π` and `2 E ≤ x Π` for some critical `x` (`Π` the product of the saturated
primes).  Then `n` has a witness. -/
theorem class_free_V_odd (E V : ℕ) (Q : Finset ℕ) (hE0 : 0 < E) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hVE : Nat.Coprime V E)
    (h2V : Nat.Coprime 2 V) (h2σ : 2 ∣ sigma 1 V)
    (hQp : ∀ x ∈ Q, x.Prime) (hQV : ∀ x ∈ Q, Nat.Coprime x V) (hQE : ∀ x ∈ Q, Nat.Coprime x E)
    (hQσ : ∀ x ∈ Q, x ∣ sigma 1 V)
    (h8 : 2 ∈ Q → 8 ∣ sigma 1 V)
    (hodd : (Q.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V)).card % 2 = 1)
    (hstarV : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ Q, ¬ p ∣ x ^ 2 + x + 1)
    (hstarQ : ∀ y ∈ Q, ¬ y ^ 2 ∣ sigma 1 V → ∀ x ∈ Q, y ≠ x → ¬ y ∣ x ^ 2 + x + 1)
    (hE1 : E ≤ ∏ x ∈ Q.filter (fun x => x ^ 2 ∣ sigma 1 V), x)
    (hE2 : ∃ x ∈ Q, ¬ x ^ 2 ∣ sigma 1 V ∧
      2 * E ≤ x * ∏ x ∈ Q.filter (fun x => x ^ 2 ∣ sigma 1 V), x) :
    ∃ m : ℕ, 0 < m ∧ m + E * (∏ x ∈ Q, x) * V ∣ sigma 1 (m * (E * (∏ x ∈ Q, x) * V)) := by
  classical
  have hself : ∀ q ∈ Q, ¬ q ∣ q ^ 2 + q + 1 := by
    intro q hq hd
    rw [show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring] at hd
    have h1 := (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 hd
    exact (hQp q hq).one_lt.ne' (Nat.dvd_one.1 h1)
  obtain ⟨S, hS⟩ : ∃ S, S = Q.filter (fun x => x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Q.filter (fun x => ¬ x ^ 2 ∣ sigma 1 V) := ⟨_, rfl⟩
  rw [← hS] at hE1 hE2
  rw [← hM] at hodd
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
  obtain ⟨x1, hx1Q, hx1c, hx1⟩ := hE2
  have hx1M : x1 ∈ M := (memM x1).2 ⟨hx1Q, hx1c⟩
  have hM3 : ∀ x ∈ M, x % 2 = 1 ∧ 3 ≤ x := by
    intro x hx
    have h1 := (memM x).1 hx
    rcases (hQp x h1.1).eq_two_or_odd with h2 | h2
    · exfalso
      apply h1.2
      have h8' := h8 (by rw [← h2]; exact h1.1)
      rw [h2]
      exact dvd_trans (by norm_num) h8'
    · have := (hQp x h1.1).two_le
      exact ⟨h2, by omega⟩
  have hS2 : ∀ x ∈ S, 2 * x ^ 2 ∣ sigma 1 V := by
    intro x hx
    have h1 := (memS x).1 hx
    rcases (hQp x h1.1).eq_two_or_odd with h2 | h2
    · have h8' := h8 (by rw [← h2]; exact h1.1)
      have e8 : 2 * x ^ 2 = 8 := by rw [h2]; norm_num
      rw [e8]
      exact h8'
    · have hc : Nat.Coprime 2 (x ^ 2) :=
        (Nat.Coprime.pow_left 2
          ((Nat.coprime_primes (hQp x h1.1) Nat.prime_two).2 (by omega))).symm
      exact hc.mul_dvd_of_dvd_of_dvd h2σ h1.2
  have hres := fclass_total2 (E := E) (V := V) M S hE0 hV hVs h2σ h2V hVW hMW
    (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
    (fun x hx => hQp x (hMQ x hx)) hM3
    (fun x hx => hQV x (hMQ x hx))
    (fun x hx => hQσ x (hMQ x hx)) (fun x hx => ((memM x).1 hx).2)
    hSp (fun x hx => hQV x (hSQ x hx)) hS2 hodd
    hVE (fun x hx => hQE x (hMQ x hx)) (fun x hx => hQE x (hSQ x hx))
    hE1 ⟨x1, hx1M, hx1⟩
  have e : E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = E * (∏ x ∈ Q, x) * V := by
    rw [← hSM]; ring
  rwa [e] at hres

/-- **Kernel form, odd number of critical primes, free cofactor.**  `n = E ∏ P`, `E ≥ 1` coprime
to the primes of `P`, `T ⊆ P` a kernel of the collision graph, `2 ∉ T`,
`Σ = ∏_{z ∈ T} (z + 1)`, `Π` the product of the saturated primes.  Assume
* size: `E ≤ Π` and `2 E ≤ x Π` for some critical prime `x` (both hold for `E = 1`);
* if `2 ∈ P` then `8 ∣ Σ`;
* the number of critical primes (`x ∈ P ∖ T` with `x² ∤ Σ`) is odd;
* (H*) if a prime `p ∈ P` divides `x² + x + 1` for another prime `x ∈ P ∖ T`, then `p` is
  saturated (`p ∉ T`, `p² ∣ Σ`).
Then `n = ∏ P` has a witness.  Here `3` may be critical and `4 ∣ Σ` is not needed. -/
theorem class_free_kernel_odd (E : ℕ) (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hE0 : 0 < E) (hEP : ∀ p ∈ P, Nat.Coprime p E)
    (hTP : T ⊆ P) (hT2 : ∀ z ∈ T, z ≠ 2) (hind : ∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1)
    (habs : ∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1)
    (h8 : 2 ∈ P → 8 ∣ ∏ z ∈ T, (z + 1))
    (hodd : (P.filter (fun x => x ∉ T ∧ ¬ x ^ 2 ∣ ∏ z ∈ T, (z + 1))).card % 2 = 1)
    (hstar : ∀ p ∈ P, ∀ x ∈ P, x ∉ T → p ≠ x → p ∣ x ^ 2 + x + 1 →
      p ∉ T ∧ p ^ 2 ∣ ∏ z ∈ T, (z + 1))
    (hE1 : E ≤ ∏ x ∈ P.filter (fun x => x ∉ T ∧ x ^ 2 ∣ ∏ z ∈ T, (z + 1)), x)
    (hE2 : ∃ x ∈ P, x ∉ T ∧ ¬ x ^ 2 ∣ ∏ z ∈ T, (z + 1) ∧
      2 * E ≤ x * ∏ x ∈ P.filter (fun x => x ∉ T ∧ x ^ 2 ∣ ∏ z ∈ T, (z + 1)), x) :
    ∃ m : ℕ, 0 < m ∧ m + E * ∏ p ∈ P, p ∣ sigma 1 (m * (E * ∏ p ∈ P, p)) := by
  classical
  have hself : ∀ q ∈ P, ¬ q ∣ q ^ 2 + q + 1 := by
    intro q hq hd
    rw [show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring] at hd
    have h1 := (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 hd
    exact (hP q hq).one_lt.ne' (Nat.dvd_one.1 h1)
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
  have h2V : Nat.Coprime 2 V := by
    rw [hVdef]
    refine Nat.Coprime.prod_right (fun z hz => ?_)
    exact (Nat.coprime_primes Nat.prime_two (hTp z hz)).2 (fun h => hT2 z hz h.symm)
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
  have hAP : ∀ x ∈ A, x ∈ P := fun x hx => ((memA x).1 hx).1
  have hSp : ∀ x ∈ S, x.Prime := fun x hx => hAp x (hSA x hx)
  have hWA : ∀ x ∈ M ∪ S, x ∈ A := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hMA x h
    · exact hSA x h
  have hMeq : M = P.filter (fun x => x ∉ T ∧ ¬ x ^ 2 ∣ ∏ z ∈ T, (z + 1)) := by
    ext x
    rw [memM x, memA x, Finset.mem_filter, hσ, and_assoc]
  have hoddM : M.card % 2 = 1 := by rw [hMeq]; exact hodd
  have hSeq : S = P.filter (fun x => x ∉ T ∧ x ^ 2 ∣ ∏ z ∈ T, (z + 1)) := by
    ext x
    rw [memS x, memA x, Finset.mem_filter, hσ, and_assoc]
  rw [← hSeq] at hE1 hE2
  obtain ⟨x1, hx1P, hx1T, hx1c, hx1⟩ := hE2
  have hx1M : x1 ∈ M := (memM x1).2 ⟨(memA x1).2 ⟨hx1P, hx1T⟩, by rw [hσ]; exact hx1c⟩
  have hVE : Nat.Coprime V E := by
    rw [hVdef]; exact Nat.Coprime.prod_left (fun z hz => hEP z (hTP hz))
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hMne
  obtain ⟨z0, hz0, _⟩ := habs x0 (hAP x0 (hMA x0 hx0)) ((memA x0).1 (hMA x0 hx0)).2
  have hz0odd : z0 % 2 = 1 := by
    rcases (hTp z0 hz0).eq_two_or_odd with h | h
    · exact absurd h (hT2 z0 hz0)
    · exact h
  have h2σ : 2 ∣ sigma 1 V := by
    rw [hσ]
    exact (Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.dvd_prod_of_mem (fun z => z + 1) hz0)
  have hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1 := by
    intro p hp hpV x hx
    rw [hVdef] at hpV
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpV
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hTp b hb)).1 hpb
    rw [this]
    intro hd
    have hxA := hWA x hx
    have hxT := ((memA x).1 hxA).2
    exact (hstar b (hTP hb) x (hAP x hxA) hxT (fun h => hxT (by rw [← h]; exact hb)) hd).1 hb
  have hMW : ∀ y ∈ M, ∀ x ∈ M ∪ S, ¬ y ∣ x ^ 2 + x + 1 := by
    intro y hy x hx hd
    have hxA := hWA x hx
    have hxT := ((memA x).1 hxA).2
    by_cases hyx : y = x
    · rw [hyx] at hd
      exact hself x (hAP x hxA) hd
    · have h2 := (hstar y (hAP y (hMA y hy)) x (hAP x hxA) hxT hyx hd).2
      rw [← hσ] at h2
      exact ((memM y).1 hy).2 h2
  have hM3 : ∀ x ∈ M, x % 2 = 1 ∧ 3 ≤ x := by
    intro x hx
    have h1 := (memM x).1 hx
    have hxP := hAP x h1.1
    rcases (hP x hxP).eq_two_or_odd with h2 | h2
    · exfalso
      apply h1.2
      have h8' := h8 (by rw [← h2]; exact hxP)
      rw [hσ, h2]
      exact dvd_trans (by norm_num) h8'
    · have := (hP x hxP).two_le
      exact ⟨h2, by omega⟩
  have hS2 : ∀ x ∈ S, 2 * x ^ 2 ∣ sigma 1 V := by
    intro x hx
    have h1 := (memS x).1 hx
    have hxP := hAP x h1.1
    rcases (hP x hxP).eq_two_or_odd with h2 | h2
    · have h8' := h8 (by rw [← h2]; exact hxP)
      have e8 : 2 * x ^ 2 = 8 := by rw [h2]; norm_num
      rw [e8, hσ]
      exact h8'
    · have hc : Nat.Coprime 2 (x ^ 2) :=
        (Nat.Coprime.pow_left 2
          ((Nat.coprime_primes (hP x hxP) Nat.prime_two).2 (by omega))).symm
      exact hc.mul_dvd_of_dvd_of_dvd h2σ h1.2
  have hres := fclass_total2 (E := E) (V := V) M S hE0 hV hVs h2σ h2V hVW
    hMW
    (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
    (fun x hx => hAp x (hMA x hx)) hM3
    (fun x hx => hAV x (hMA x hx))
    (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
    hSp (fun x hx => hAV x (hSA x hx)) hS2 hoddM
    hVE (fun x hx => hEP x (hAP x (hMA x hx))) (fun x hx => hEP x (hAP x (hSA x hx)))
    hE1 ⟨x1, hx1M, hx1⟩
  have e : E * (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = E * ∏ x ∈ P, x := by
    rw [← hPAT, ← hSM, ← hVdef]; ring
  rwa [e] at hres

end A248008

#print axioms A248008.class_free_kernel_odd
#print axioms A248008.class_free_V_odd
