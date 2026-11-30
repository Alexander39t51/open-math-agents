import ClassTotal

/-!
# A248008: the class `≡ 5 (mod 6)` with a general unmerged part `V`

`vclass_total`: `n = (∏ M) · V` where `gcd(V, σ(V)) = 1`, every prime of `V` is `≡ 2 (mod 3)`,
`σ(V)` is even, and `M` is any finite set of primes `≡ 5 (mod 6)`, coprime to `V`, each dividing
`σ(V)` exactly once and with `gcd(x + 1, V) = 1` (switchable).  Then `n` has a witness.
`V = r` prime is `class_total`.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
theorem vclass_switch {V u : ℕ} (X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXV : ∀ x ∈ X, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hR1V : ∀ y ∈ R, Nat.Coprime (y + 1) V)
    (hXp : ∀ x ∈ X, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * u))
    (hXu : (∏ x ∈ X, x) ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card + 1)
    (hsize : 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ X, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ X, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ X, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hXu hsize ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hXp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hXp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ X, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hXV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod hp (hcl p hp hpV) X hXp hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      have : 2 * P ≤ K := by rw [hP]; exact hsize
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_H (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (2 * u))
    (D0 := sigma 1 (K ^ 2) * (P * u)) (L := 2) X R ({1, 2} : Finset ℕ) hRp hXp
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
      exact (Nat.coprime_primes (hRp y hy) (hXp x hx)).2 (by have := hXR x hx y hy; omega))
    hRV
    (fun y hy => Nat.coprime_one_right _)
    hR1V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) X hXp
      · exact ndvd_prime hyp Nat.prime_two (by omega))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (hXu.mul_left P |>.mul_left _)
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
    (fun p hp hpK => Or.inl (hmem p hp hpK))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ X.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase X (fun z => z) hx]
      have hxK' : ¬ x ∣ ∏ z ∈ X.erase x, z := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have hbX : b ∈ X := Finset.mem_of_mem_erase hb
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hXp b hbX)).1 hxb
        rw [← this] at hb
        exact (Finset.notMem_erase x X) hb
      have hxP : ¬ x ∣ ∏ y ∈ R, y := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hRp b hb)).1 hxb
        have := hXR x hx b hb
        omega
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ X.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
        ((hxp.coprime_iff_not_dvd).1 (hXV x hx))))
    hxK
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
theorem vclass_switch_even {V u : ℕ} (X R : Finset ℕ) (hV : 0 < V)
    (hVs : Nat.Coprime V (sigma 1 V)) (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2)
    (hXV : ∀ x ∈ X, Nat.Coprime x V) (hRV : ∀ y ∈ R, Nat.Coprime y V)
    (hR1V : ∀ y ∈ R, Nat.Coprime (y + 1) V)
    (hXp : ∀ x ∈ X, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * u))
    (hXu : (∏ x ∈ X, x) ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card) (hXne : X.Nonempty)
    (hsize : ∏ y ∈ R, y ≤ ∏ x ∈ X, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ X, x) * V ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ X, x) * V)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ X, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hXu hsize ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hXp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hsVpos : 0 < sigma 1 V := lt_of_lt_of_le hV (self_le_sigma hV)
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hXp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ X, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  have cKV : Nat.Coprime K V := by
    rw [hK]; exact Nat.Coprime.prod_left (fun x hx => hXV x hx)
  have cVsK : Nat.Coprime V (sigma 1 (K ^ 2)) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpV hps
    rw [hK] at hps
    exact not_dvd_sigma_sq_prod hp (hcl p hp hpV) X hXp hps
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      obtain ⟨x0, hx0⟩ := hXne
      have h1 := Nat.le_of_dvd hKpos (hxK x0 hx0)
      have h2 := (hXp x0 hx0).two_le
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_H (E := 1) (K := K) (V := V) (U := sigma 1 (K ^ 2) * (2 * u))
    (D0 := sigma 1 (K ^ 2) * (2 * (P * u))) (L := 1) X R ({1} : Finset ℕ) hRp hXp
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
      exact (Nat.coprime_primes (hRp y hy) (hXp x hx)).2 (by have := hXR x hx y hy; omega))
    hRV
    (fun y hy => Nat.coprime_one_right _)
    hR1V
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) X hXp
      · exact ndvd_prime hyp Nat.prime_two (by omega))
    (by rw [← hP]; ring)
    (by
      rw [hu, ← hP]
      exact dvd_of_eq (by ring))
    (((hXu.mul_left P).mul_left 2).mul_left _)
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
    (fun p hp hpK => Or.inl (hmem p hp hpK))
    (by
      intro x hxp hxd
      have hx := hmem x hxp hxd
      have hsplit : K = x * ∏ z ∈ X.erase x, z := by
        rw [hK, ← Finset.mul_prod_erase X (fun z => z) hx]
      have hxK' : ¬ x ∣ ∏ z ∈ X.erase x, z := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have hbX : b ∈ X := Finset.mem_of_mem_erase hb
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hXp b hbX)).1 hxb
        rw [← this] at hb
        exact (Finset.notMem_erase x X) hb
      have hxP : ¬ x ∣ ∏ y ∈ R, y := by
        intro h
        obtain ⟨b, hb, hxb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hxp) _).1 h
        have : x = b := (Nat.prime_dvd_prime_iff_eq hxp (hRp b hb)).1 hxb
        have := hXR x hx b hb
        omega
      have e : 1 * (∏ y ∈ R, y) * K * V = x * ((∏ y ∈ R, y) * (∏ z ∈ X.erase x, z) * V) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK')
        ((hxp.coprime_iff_not_dvd).1 (hXV x hx))))
    hxK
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
/-- **Class theorem with a general unmerged part.** -/
theorem vclass_total {V : ℕ} (M : Finset ℕ) (hV : 0 < V) (hVs : Nat.Coprime V (sigma 1 V))
    (hcl : ∀ p : ℕ, p.Prime → p ∣ V → p % 3 = 2) (h2 : 2 ∣ sigma 1 V)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hMV : ∀ x ∈ M, Nat.Coprime x V)
    (hM1V : ∀ x ∈ M, Nat.Coprime (x + 1) V) (hM1 : ∀ x ∈ M, x ∣ sigma 1 V)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ sigma 1 V) (hMne : M.Nonempty) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * V ∣ sigma 1 (m * ((∏ x ∈ M, x) * V)) := by
  obtain ⟨X, R, hU, hD, hO, hC⟩ := split_half M.card M rfl
  have hXM : ∀ x ∈ X, x ∈ M := fun x hx => by rw [← hU]; exact Finset.mem_union_left _ hx
  have hRM : ∀ y ∈ R, y ∈ M := fun y hy => by rw [← hU]; exact Finset.mem_union_right _ hy
  have hprod : ∏ x ∈ M, x = (∏ x ∈ X, x) * ∏ y ∈ R, y := by
    rw [← hU]; exact Finset.prod_union hD
  have hXne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      have hR0 : R.card = 0 := by
        rcases hC with h1 | h1 <;> simp at h1 <;> omega
      have : R = ∅ := Finset.card_eq_zero.1 hR0
      subst this
      simp at hU
      exact hMne.ne_empty hU.symm
    · exact h
  obtain ⟨t, ht⟩ : (∏ x ∈ M, x) ∣ sigma 1 V :=
    Finset.prod_primes_dvd (sigma 1 V) (fun x hx => Nat.prime_iff.1 (hMp x hx)) hM1
  have hodd : Nat.Coprime 2 (∏ x ∈ M, x) := by
    refine Nat.Coprime.prod_right (fun x hx => ?_)
    have := hM6 x hx
    exact (Nat.coprime_primes Nat.prime_two (hMp x hx)).2 (by omega)
  have h2t : 2 ∣ t := by
    have : 2 ∣ (∏ x ∈ M, x) * t := by rw [← ht]; exact h2
    exact hodd.dvd_of_dvd_mul_left this
  obtain ⟨u', rfl⟩ := h2t
  have hyt : ∀ y ∈ M, ¬ y ∣ 2 * u' := by
    intro y hy hd
    apply hM2 y hy
    rw [ht, ← Finset.mul_prod_erase M (fun z => z) hy, pow_two]
    obtain ⟨v, hv⟩ := hd
    exact ⟨(∏ z ∈ M.erase y, z) * v, by rw [hv]; ring⟩
  have hu : sigma 1 V = 2 * ((∏ y ∈ R, y) * ((∏ x ∈ X, x) * u')) := by
    rw [ht, hprod]; ring
  have hRu : ∀ y ∈ R, ¬ y ∣ (∏ x ∈ X, x) * u' := by
    intro y hy
    have hyp := hMp y (hRM y hy)
    refine ndvd_mul hyp ?_ (fun h => hyt y (hRM y hy) (h.mul_left 2))
    intro h
    obtain ⟨b, hb, hyb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hyp) _).1 h
    have : y = b := (Nat.prime_dvd_prime_iff_eq hyp (hMp b (hXM b hb))).1 hyb
    have := hO b hb y hy
    omega
  have hbounds := prod_lower_le (X := X) (R := R) hO
    (fun x hx => (hMp x (hXM x hx)).two_le) (fun y hy => (hMp y (hRM y hy)).pos)
  have e : (∏ y ∈ R, y) * (∏ x ∈ X, x) * V = (∏ x ∈ M, x) * V := by rw [hprod]; ring
  rcases hC with hC | hC
  · have := vclass_switch_even (V := V) (u := (∏ x ∈ X, x) * u') X R hV hVs hcl
      (fun x hx => hMV x (hXM x hx)) (fun y hy => hMV y (hRM y hy))
      (fun y hy => hM1V y (hRM y hy))
      (fun x hx => hMp x (hXM x hx)) (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu
      (dvd_mul_right _ _) hRu (by omega) hXne (hbounds.1 (by omega))
    rwa [e] at this
  · have := vclass_switch (V := V) (u := (∏ x ∈ X, x) * u') X R hV hVs hcl
      (fun x hx => hMV x (hXM x hx)) (fun y hy => hMV y (hRM y hy))
      (fun y hy => hM1V y (hRM y hy))
      (fun x hx => hMp x (hXM x hx)) (fun y hy => hMp y (hRM y hy))
      (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu
      (dvd_mul_right _ _) hRu (by omega) (hbounds.2 (by omega))
    rwa [e] at this

end A248008

#print axioms A248008.vclass_total
