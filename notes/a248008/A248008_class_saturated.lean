import ClassTotal

/-!
# A248008: the class `≡ 5 (mod 6)` with saturated merged primes

`vclass_total_sat` extends `vclass_total` (file `ClassGen`): `n = (∏ M) · (∏ S) · V` where
`gcd(V, σ(V)) = 1`, every prime of `V` is `≡ 2 (mod 3)`, `σ(V)` is even,

* `M` is any finite set of primes `≡ 5 (mod 6)`, coprime to `V`, each dividing `σ(V)` exactly
  once and with `gcd(x + 1, V) = 1` (switchable), and
* `S` is any finite set of odd primes coprime to `V` with `x² ∣ σ(V)` (saturated; no residue
  condition and no condition on `x + 1`).

Then `n` has a witness.  A saturated prime `x` sits in `K` with `x² ∣ D₀`, so `x ∥ D - n` for every
option `D` and it never kills an option; it only makes `D₀ = σ(K²) σ(V) / 2` larger.
`S = ∅` is `vclass_total`.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
theorem vclass_switch_sat {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hR1V : ∀ y ∈ R, Nat.Coprime (y + 1) V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 1)
    (hsize : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize ⊢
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
      have : 2 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_H (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (2 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 2) X R ({1, 2} : Finset ℕ) hRp (fun x hx => hWp x (hXW hx))
    (by rw [Finset.card_pair (by norm_num)]; omega) (by norm_num)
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
    hR1V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) W hWp
      · exact ndvd_prime hyp Nat.prime_two (by omega))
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
      rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega)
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
      rcases hh with rfl | rfl
      · -- `x ∣ y + 2`
        have e : 2 * (y + 1) - 1 * y = y + 2 := by omega
        rw [e] at hd
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      · have e : 2 * (y + 1) - 2 * y = 2 := by omega
        rw [e] at hd
        have hle := Nat.le_of_dvd (by omega) hd
        omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm


open PQR in

set_option maxHeartbeats 4000000 in
theorem vclass_switch_even_sat {V u : ℕ} (W X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXW : X ⊆ W)
    (hWV : ∀ x ∈ W, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hR1V : ∀ y ∈ R, Nat.Coprime (y + 1) V)
    (hWp : ∀ x ∈ W, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * u))
    (hWu : (∏ x ∈ W, x) ∣ u) (hsat : ∀ x ∈ W, x ∉ X → x ^ 2 ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card) (hXne : X.Nonempty)
    (hsize : ∏ y ∈ R, y ≤ ∏ x ∈ W, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ W, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ W, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ W, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hWu hsize ⊢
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
      obtain ⟨x0, hx0⟩ := hXne
      have h1 := Nat.le_of_dvd hKpos (hxK x0 (hXW hx0))
      have h2 := (hWp x0 (hXW hx0)).two_le
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_H (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (2 * u))
    (D0 := sigma 1 (K ^ 2) * (2 * (P * u))) (L := 1) X R ({1} : Finset ℕ) hRp (fun x hx => hWp x (hXW hx))
    (by rw [Finset.card_singleton]; omega) (by norm_num)
    (by
      intro h hh
      simp only [Finset.mem_singleton] at hh
      subst hh; norm_num)
    (by
      intro h hh
      simp only [Finset.mem_singleton] at hh
      subst hh; norm_num)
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
    hR1V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) W hWp
      · exact ndvd_prime hyp Nat.prime_two (by omega))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (((hWu.mul_left P).mul_left 2).mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (2 * (P * u)) * 1 = sigma 1 (K ^ 2) * sigma 1 V := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (Nat.Coprime.mul_right cVsK hVs).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 1 * P * K * V ≤ K ^ 2 * V := by
        have : P ≤ K := by rw [hP]; exact hsize
        calc 1 * P * K * V = P * (K * V) := by ring
          _ ≤ K * (K * V) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * V := by ring
      have h2 : K ^ 2 * V < sigma 1 (K ^ 2) * sigma 1 V :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (self_le_sigma hV) hsVpos
      have e : sigma 1 (K ^ 2) * sigma 1 V = sigma 1 (K ^ 2) * (2 * (P * u)) := by
        rw [hu, ← hP]
      rw [e] at h2
      exact lt_of_le_of_lt h1 h2)
    (by
      intro p hp hpK
      by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (hsat p (hmem p hp hpK) hpX) _) _) _))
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
      simp only [Finset.mem_singleton] at hh hh'
      omega)
    (by
      intro x hx y hy y' hy' hlt hd
      have := hXR x hx y' hy'
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
    (by
      intro x hx h hh y hy hd
      simp only [Finset.mem_singleton] at hh
      subst hh
      have hx6 := hX6 x hx
      have e : 1 * (y + 1) - 1 * y = 1 := by omega
      rw [e] at hd
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
  obtain ⟨m, hm0, hm⟩ := hres
  refine ⟨m, hm0, ?_⟩
  rw [one_mul] at hm
  exact hm

open PQR in
set_option maxHeartbeats 2000000 in
/-- The class `≡ 5 (mod 6)` with saturated primes: `n = (∏ M) (∏ S) V`. -/
theorem vclass_total_sat {V : ℕ} (M S : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h2 : 2 ∣ sigma 1 V)
    (hMS : Disjoint M S)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1V : ∀ x ∈ M, Nat.Coprime (x + 1) V) (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V)
    (hSp : ∀ x ∈ S, x.Prime) (hS2 : ∀ x ∈ S, x ≠ 2) (hSV : ∀ x ∈ S, Nat.Coprime x V)
    (hSs : ∀ x ∈ S, x ^ 2 ∣ sigma 1 V) (hne : (M ∪ S).Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * (∏ x ∈ S, x) * V ∣
      sigma 1 (m * ((∏ x ∈ M, x) * (∏ x ∈ S, x) * V)) := by
  obtain ⟨X, R, hU, hD, hO, hC⟩ := split_half M.card M rfl
  have hXM : ∀ x ∈ X, x ∈ M := fun x hx => by rw [← hU]; exact Finset.mem_union_left _ hx
  have hRM : ∀ y ∈ R, y ∈ M := fun y hy => by rw [← hU]; exact Finset.mem_union_right _ hy
  have hprod : ∏ x ∈ M, x = (∏ x ∈ X, x) * ∏ y ∈ R, y := by
    rw [← hU]; exact Finset.prod_union hD
  have hXS : Disjoint X S := Finset.disjoint_of_subset_left (fun x hx => hXM x hx) hMS
  have hRS : ∀ y ∈ R, y ∉ S := fun y hy hyS => Finset.disjoint_left.1 hMS (hRM y hy) hyS
  have hW : ∏ x ∈ X ∪ S, x = (∏ x ∈ X, x) * ∏ x ∈ S, x := Finset.prod_union hXS
  have hRdvd : (∏ y ∈ R, y) ∣ sigma 1 V :=
    Finset.prod_primes_dvd (sigma 1 V) (fun y hy => Nat.prime_iff.1 (hMp y (hRM y hy)))
      (fun y hy => hM1 y (hRM y hy))
  have hRodd : Nat.Coprime 2 (∏ y ∈ R, y) := by
    refine Nat.Coprime.prod_right (fun y hy => ?_)
    have := hM6 y (hRM y hy)
    exact (Nat.coprime_primes Nat.prime_two (hMp y (hRM y hy))).2 (by omega)
  obtain ⟨u, hu⟩ : 2 * (∏ y ∈ R, y) ∣ sigma 1 V := hRodd.mul_dvd_of_dvd_of_dvd h2 hRdvd
  have hu' : sigma 1 V = 2 * ((∏ y ∈ R, y) * u) := by rw [hu]; ring
  have hRu : ∀ y ∈ R, ¬ y ∣ u := by
    intro y hy hd
    apply hM2 y (hRM y hy)
    rw [hu', ← Finset.mul_prod_erase R (fun z => z) hy, pow_two]
    obtain ⟨v, hv⟩ := hd
    exact ⟨2 * (∏ z ∈ R.erase y, z) * v, by rw [hv]; ring⟩
  have hcop : ∀ x : ℕ, x.Prime → x ≠ 2 → (∀ y ∈ R, x ≠ y) →
      Nat.Coprime x (2 * ∏ y ∈ R, y) := by
    intro x hx hx2 hxR
    exact Nat.Coprime.mul_right ((Nat.coprime_primes hx Nat.prime_two).2 hx2)
      (Nat.Coprime.prod_right (fun y hy =>
        (Nat.coprime_primes hx (hMp y (hRM y hy))).2 (hxR y hy)))
  have hXu : ∀ x ∈ X, x ∣ u := by
    intro x hx
    have hxp := hMp x (hXM x hx)
    have h6 := hM6 x (hXM x hx)
    have hc := hcop x hxp (by omega) (fun y hy => by have := hO x hx y hy; omega)
    have h1 : x ∣ 2 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hM1 x (hXM x hx)
    exact hc.dvd_of_dvd_mul_left h1
  have hSu : ∀ x ∈ S, x ^ 2 ∣ u := by
    intro x hx
    have hxp := hSp x hx
    have hc := hcop x hxp (hS2 x hx) (fun y hy heq => hRS y hy (by rw [← heq]; exact hx))
    have h1 : x ^ 2 ∣ 2 * (∏ y ∈ R, y) * u := by rw [← hu]; exact hSs x hx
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
    rw [hW]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun x hx => (hSp x hx).pos))
  have hbounds := prod_lower_le (X := X) (R := R) hO
    (fun x hx => (hMp x (hXM x hx)).two_le) (fun y hy => (hMp y (hRM y hy)).pos)
  have e : (∏ y ∈ R, y) * (∏ x ∈ X ∪ S, x) * V = (∏ x ∈ M, x) * (∏ x ∈ S, x) * V := by
    rw [hW, hprod]; ring
  by_cases hXne : X.Nonempty
  · rcases hC with hC | hC
    · have := vclass_switch_even_sat (V := V) (u := u) (X ∪ S) X R hV hVs hcl
        Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy))
        (fun y hy => hM1V y (hRM y hy)) hWp (fun y hy => hMp y (hRM y hy))
        (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu'
        hWu hsat hRu (by omega) hXne (le_trans (hbounds.1 (by omega)) hXle)
      rwa [e] at this
    · have := vclass_switch_sat (V := V) (u := u) (X ∪ S) X R hV hVs hcl
        Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy))
        (fun y hy => hM1V y (hRM y hy)) hWp (fun y hy => hMp y (hRM y hy))
        (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu'
        hWu hsat hRu (by omega) (le_trans (hbounds.2 (by omega)) hXle)
      rwa [e] at this
  · -- no critical prime: `M = ∅`, every merged prime is saturated
    have hX0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hXne
    have hR0 : R = ∅ := by
      have hc0 : R.card = 0 := by
        rcases hC with h1 | h1 <;> rw [hX0, Finset.card_empty] at h1 <;> omega
      exact Finset.card_eq_zero.1 hc0
    have hSne : S.Nonempty := by
      rw [← hU, hX0, hR0, Finset.empty_union, Finset.empty_union] at hne
      exact hne
    have hsize : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X ∪ S, x := by
      obtain ⟨s0, hs0⟩ := hSne
      have h1 : s0 ∣ ∏ x ∈ X ∪ S, x :=
        Finset.dvd_prod_of_mem (fun z => z) (Finset.mem_union_right _ hs0)
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => (hWp x hx).pos)) h1
      have h3 := (hSp s0 hs0).two_le
      rw [hR0, Finset.prod_empty]
      omega
    have := vclass_switch_sat (V := V) (u := u) (X ∪ S) X R hV hVs hcl
      Finset.subset_union_left hWV (fun y hy => hMV y (hRM y hy))
      (fun y hy => hM1V y (hRM y hy)) hWp (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu'
      hWu hsat hRu (by omega) hsize
    rwa [e] at this

end A248008

#print axioms A248008.vclass_switch_sat
#print axioms A248008.vclass_switch_even_sat
#print axioms A248008.vclass_total_sat
