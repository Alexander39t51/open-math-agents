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
no prime of `P` divides `x² + x + 1` for another prime `x ∈ P ∖ T`.  Then `n = ∏ P` has a
witness.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
/-- The universal switch with `L = 2`, `c = 2`, divisor options `1, 2`.  Needs
`|X| ≤ |R| + 1`; the primes may be any odd primes (`3` included). -/
theorem fclass_univ2 {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ W, ¬ p ∣ x ^ 2 + x + 1)
    (hRW : ∀ y ∈ R, ∀ x ∈ W, ¬ y ∣ x ^ 2 + x + 1)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (h2V : Nat.Coprime 2 V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX5 : ∀ x ∈ X, x % 2 = 1 ∧ 3 ≤ x) (hR5 : ∀ y ∈ R, y % 2 = 1 ∧ 3 ≤ y)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 1)
    (hsize : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ W, x)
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
    exact not_dvd_sigma_sq_prod_of hp W hWp (hVW p hp hpV) hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 2 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_c (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (2 * u))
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
      have h1 : 2 * (1 * P * K * V) ≤ K ^ 2 * V := by
        have : 2 * P ≤ K := by rw [hP]; exact hsize
        calc 2 * (1 * P * K * V) = (2 * P) * (K * V) := by ring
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
      have hPy : P * y ≤ K := by rw [hP]; exact hsizeR y hy
      have h1 : 1 * P * K * V * y ≤ K ^ 2 * V := by
        calc 1 * P * K * V * y = (P * y) * (K * V) := by ring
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
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ W.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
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
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm


open PQR in
set_option maxHeartbeats 2000000 in
/-- `n = (∏ M) (∏ S) V`: an odd number of critical primes `M` (odd primes, `3` allowed),
saturated primes `S` (any primes with `2 x² ∣ σ(V)`), `σ(V)` even. -/
theorem fclass_total2 {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (h2 : 2 ∣ sigma 1 V) (h2V : Nat.Coprime 2 V)
    (hVW : ∀ p : ℕ, p.Prime → p ∣ V → ∀ x ∈ M ∪ S, ¬ p ∣ x ^ 2 + x + 1)
    (hMW : ∀ y ∈ M, ∀ x ∈ M ∪ S, ¬ y ∣ x ^ 2 + x + 1)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM3 : ∀ x ∈ M, x % 2 = 1 ∧ 3 ≤ x) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hS2 : ∀ x ∈ S, 2 * x ^ 2 ∣ sigma 1 V) (hodd : M.card % 2 = 1) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  classical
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
  have hxs2 : 2 ≤ xs := (hMp xs hxsM).two_le
  have hsize : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
    refine le_trans ?_ hXle
    rw [hXprod]
    exact Nat.mul_le_mul hxs2 hRX'
  have hsizeR : ∀ y ∈ R, (∏ y ∈ R, y) * y ≤ ∏ x ∈ X ∪ S, x := by
    intro y hy
    refine le_trans ?_ hXle
    rw [hXprod, mul_comm xs]
    have hylt := (hEM y (hRE y hy)).2
    exact Nat.mul_le_mul hRX' (by omega)
  have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
    rw [hWX, hprod]; ring
  have := fclass_univ2 (V := V) (u := u) (X ∪ S) X R hV hVs
    (fun p hp hpV x hx => hVW p hp hpV x (hWsub x hx))
    (fun y hy x hx => hMW y (hRM y hy) x (hWsub x hx))
    Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy)) h2V
    hWp (fun y hy => hMp y (hRM y hy))
    (fun x hx => hM3 x (hXM x hx)) (fun y hy => hM3 y (hRM y hy)) hOX hu'
    hWu hsat hRu hXcard hsize hsizeR
  rwa [e] at this

/-- **Kernel form, odd number of critical primes.**  `P` a set of primes, `T ⊆ P` a kernel of
the collision graph, `2 ∉ T`, `Σ = ∏_{z ∈ T} (z + 1)`.  Assume
* if `2 ∈ P` then `8 ∣ Σ`;
* the number of critical primes (`x ∈ P ∖ T` with `x² ∤ Σ`) is odd;
* no prime of `P` divides `x² + x + 1` for another prime `x ∈ P ∖ T`.
Then `n = ∏ P` has a witness.  Here `3` may be critical and `4 ∣ Σ` is not needed. -/
theorem class_free_kernel_odd (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hTP : T ⊆ P) (hT2 : ∀ z ∈ T, z ≠ 2) (hind : ∀ z ∈ T, ∀ w ∈ T, ¬ z ∣ w + 1)
    (habs : ∀ x ∈ P, x ∉ T → ∃ z ∈ T, x ∣ z + 1)
    (h8 : 2 ∈ P → 8 ∣ ∏ z ∈ T, (z + 1))
    (hodd : (P.filter (fun x => x ∉ T ∧ ¬ x ^ 2 ∣ ∏ z ∈ T, (z + 1))).card % 2 = 1)
    (hstar : ∀ p ∈ P, ∀ x ∈ P, x ∉ T → p ≠ x → ¬ p ∣ x ^ 2 + x + 1) :
    ∃ m : ℕ, 0 < m ∧ m + ∏ p ∈ P, p ∣ sigma 1 (m * ∏ p ∈ P, p) := by
  classical
  have hstar' : ∀ p ∈ P, ∀ q ∈ P, q ∉ T → ¬ p ∣ q ^ 2 + q + 1 := by
    intro p hp q hq hqT hd
    by_cases hpq : p = q
    · rw [hpq, show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring] at hd
      have h1 := (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 hd
      exact (hP q hq).one_lt.ne' (Nat.dvd_one.1 h1)
    · exact hstar p hp q hq hqT hpq hd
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
    exact hstar' b (hTP hb) x (hAP x (hWA x hx)) ((memA x).1 (hWA x hx)).2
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
  have hres := fclass_total2 (V := V) M S hV hVs h2σ h2V hVW
    (fun y hy x hx => hstar' y (hAP y (hMA y hy)) x (hAP x (hWA x hx))
      ((memA x).1 (hWA x hx)).2)
    (Finset.disjoint_left.2 (fun x hxM hxS => ((memM x).1 hxM).2 ((memS x).1 hxS).2))
    (fun x hx => hAp x (hMA x hx)) hM3
    (fun x hx => hAV x (hMA x hx))
    (fun x hx => hAσ x (hMA x hx)) (fun x hx => ((memM x).1 hx).2)
    hSp (fun x hx => hAV x (hSA x hx)) hS2 hoddM
  have e : (∏ x ∈ M, x) * (∏ x ∈ S, x) * V = ∏ x ∈ P, x := by
    rw [← hPAT, ← hSM, ← hVdef]; ring
  rwa [e] at hres

end A248008

#print axioms A248008.class_free_kernel_odd
