import ClassSwitch

/-!
# A248008: `n = (∏ M) · r` with every prime of `M` dividing `r + 1` — any number of primes

`class_total`: `r ≡ 2 (mod 3)` prime, `M` any finite set of primes `≡ 5 (mod 6)`, each dividing
`r + 1` exactly once.  Then `n = (∏ M) · r` has a witness.  The proof splits `M` into an upper
half `X` (merged, critical) and a lower half `R` (switched), and applies the switching theorem.
-/

open ArithmeticFunction

namespace A248008

open PQR in
set_option maxHeartbeats 4000000 in
theorem class_switch_even {r u : ℕ} (X R : Finset ℕ) (hr : r.Prime) (hr3 : r % 3 = 2)
    (hXp : ∀ x ∈ X, x.Prime) (hRp : ∀ y ∈ R, y.Prime)
    (hX6 : ∀ x ∈ X, x % 6 = 5) (hR6 : ∀ y ∈ R, y % 6 = 5)
    (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x)
    (hu : r + 1 = 2 * ((∏ y ∈ R, y) * u))
    (hXu : (∏ x ∈ X, x) ∣ u) (hRu : ∀ y ∈ R, ¬ y ∣ u)
    (hcard : X.card ≤ R.card) (hXne : X.Nonempty)
    (hsize : ∏ y ∈ R, y ≤ ∏ x ∈ X, x) :
    ∃ m : ℕ, 0 < m ∧
      m + (∏ y ∈ R, y) * (∏ x ∈ X, x) * r ∣ sigma 1 (m * ((∏ y ∈ R, y) * (∏ x ∈ X, x) * r)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∏ x ∈ X, x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ R, y := ⟨_, rfl⟩
  rw [← hK] at hXu hsize ⊢
  have hKpos : 0 < K := by rw [hK]; exact Finset.prod_pos (fun x hx => (hXp x hx).pos)
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun y hy => (hRp y hy).pos)
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu; simp at hu
    · exact h
  have hr5 : 5 ≤ r := by
    have := hr.two_le
    by_contra hlt
    have hr4 : r ≤ 4 := by omega
    interval_cases r
    · omega
    · omega
    · omega
  have hmem : ∀ p : ℕ, p.Prime → p ∣ K → p ∈ X := by
    intro p hp hpd
    rw [hK] at hpd
    obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.1 hp) _).1 hpd
    have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hXp b hb)).1 hpb
    rw [this]; exact hb
  have hxK : ∀ x ∈ X, x ∣ K := fun x hx => by rw [hK]; exact Finset.dvd_prod_of_mem _ hx
  have hyP : ∀ y ∈ R, y ∣ P := fun y hy => by rw [hP]; exact Finset.dvd_prod_of_mem _ hy
  -- every prime of `X ∪ R` divides `r + 1`, hence differs from `r`
  have hx_r1 : ∀ x ∈ X, x ∣ r + 1 := fun x hx => by
    rw [hu, ← hP]; exact (((hxK x hx).trans hXu).mul_left P).mul_left 2
  have hy_r1 : ∀ y ∈ R, y ∣ r + 1 := fun y hy => by
    rw [hu, ← hP]; exact ((hyP y hy).mul_right u).mul_left 2
  have rr := not_dvd_succ_self hr.two_le
  have hxr : ∀ x ∈ X, x ≠ r := fun x hx e => rr (e ▸ hx_r1 x hx)
  have hyr : ∀ y ∈ R, y ≠ r := fun y hy e => rr (e ▸ hy_r1 y hy)
  have cKr : Nat.Coprime K r := by
    rw [hK]
    exact Nat.Coprime.prod_left (fun x hx => (Nat.coprime_primes (hXp x hx) hr).2 (hxr x hx))
  have hsK : ¬ r ∣ sigma 1 (K ^ 2) := by rw [hK]; exact not_dvd_sigma_sq_prod hr hr3 X hXp
  have hKsq : K ^ 2 < sigma 1 (K ^ 2) := by
    have hK2 : 2 ≤ K := by
      obtain ⟨x0, hx0⟩ := hXne
      have h1 := Nat.le_of_dvd hKpos (hxK x0 hx0)
      have h2 := (hXp x0 hx0).two_le
      omega
    exact lt_sigma (by nlinarith)
  have hres := switch_merge_H (E := 1) (K := K) (V := r) (U := sigma 1 (K ^ 2) * (2 * u))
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
    cKr (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    (by
      intro y hy
      rw [hK]
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      exact (Nat.coprime_primes (hRp y hy) (hXp x hx)).2 (by have := hXR x hx y hy; omega))
    (fun y hy => (Nat.coprime_primes (hRp y hy) hr).2 (hyr y hy))
    (fun y hy => Nat.coprime_one_right _)
    (by
      intro y hy
      refine (cop hr ?_).symm
      intro hd
      have h1 := Nat.le_of_dvd (Nat.succ_pos y) hd
      have h2 : y ≤ P := Nat.le_of_dvd hPpos (hyP y hy)
      have h3 : P ≤ P * u := Nat.le_mul_of_pos_right P hupos
      rw [← hP] at hu
      omega)
    (by
      intro y hy
      have hyp := hRp y hy
      have h6 := hR6 y hy
      refine ndvd_mul hyp ?_ (ndvd_mul hyp ?_ (hRu y hy))
      · rw [hK]; exact not_dvd_sigma_sq_prod hyp (by omega) X hXp
      · exact ndvd_prime hyp Nat.prime_two (by omega))
    (by rw [← hP]; ring)
    (by
      rw [sigma_p hr, hu, ← hP]
      exact dvd_of_eq (by ring))
    (((hXu.mul_left P).mul_left 2).mul_left _)
    (by
      have e : sigma 1 (K ^ 2) * (2 * (P * u)) * 1 = sigma 1 (K ^ 2) * (r + 1) := by
        rw [hu, ← hP]; ring
      rw [e]
      exact (cop hr (ndvd_mul hr hsK rr)).symm)
    (by
      -- `n < D₀`
      rw [← hP]
      have h1 : 1 * P * K * r ≤ K ^ 2 * r := by
        have : P ≤ K := by rw [hP]; exact hsize
        calc 1 * P * K * r = P * (K * r) := by ring
          _ ≤ K * (K * r) := Nat.mul_le_mul_right _ this
          _ = K ^ 2 * r := by ring
      have h2 : K ^ 2 * r < sigma 1 (K ^ 2) * (r + 1) :=
        Nat.mul_lt_mul_of_lt_of_le hKsq (Nat.le_succ r) (Nat.succ_pos r)
      have e : sigma 1 (K ^ 2) * (r + 1) = sigma 1 (K ^ 2) * (2 * (P * u)) := by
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
      have e : 1 * (∏ y ∈ R, y) * K * r = x * ((∏ y ∈ R, y) * (∏ z ∈ X.erase x, z) * r) := by
        rw [hsplit]; ring
      rw [e]
      exact not_sq hxp (ndvd_mul hxp (ndvd_mul hxp hxP hxK') (ndvd_prime hxp hr (hxr x hx))))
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


/-- Split a finite set of naturals into an upper part `X` and a lower part `R` with
`|X| = |R|` or `|X| = |R| + 1`. -/
lemma split_half : ∀ (k : ℕ) (M : Finset ℕ), M.card = k → ∃ X R : Finset ℕ,
    X ∪ R = M ∧ Disjoint X R ∧ (∀ x ∈ X, ∀ y ∈ R, y < x) ∧
    (X.card = R.card ∨ X.card = R.card + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hM
    rcases Nat.lt_or_ge k 2 with hk | hk
    · refine ⟨M, ∅, by simp, by simp, by simp, ?_⟩
      simp only [Finset.card_empty]; omega
    · have hne : M.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨a, ha_def⟩ : ∃ a, a = M.min' hne := ⟨_, rfl⟩
      obtain ⟨b, hb_def⟩ : ∃ b, b = M.max' hne := ⟨_, rfl⟩
      have ha : a ∈ M := by rw [ha_def]; exact Finset.min'_mem M hne
      have hb : b ∈ M := by rw [hb_def]; exact Finset.max'_mem M hne
      have hab : a < b := by
        rw [ha_def, hb_def]; exact Finset.min'_lt_max'_of_card M (by omega)
      have hamin : ∀ z ∈ M, a ≤ z := fun z hz => by rw [ha_def]; exact Finset.min'_le M z hz
      have hbmax : ∀ z ∈ M, z ≤ b := fun z hz => by rw [hb_def]; exact Finset.le_max' M z hz
      have hb' : b ∈ M.erase a := Finset.mem_erase.2 ⟨hab.ne', hb⟩
      have hc : ((M.erase a).erase b).card = k - 2 := by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hM]; omega
      obtain ⟨X', R', hU, hD, hO, hC⟩ := ih (k - 2) (by omega) ((M.erase a).erase b) hc
      have hsub : ∀ z, z ∈ X' ∨ z ∈ R' → z ∈ M ∧ z ≠ a ∧ z ≠ b := by
        intro z hz
        have h0 : z ∈ (M.erase a).erase b := by rw [← hU]; exact Finset.mem_union.2 hz
        have h1 := Finset.mem_erase.1 h0
        have h2 := Finset.mem_erase.1 h1.2
        exact ⟨h2.2, h2.1, h1.1⟩
      refine ⟨insert b X', insert a R', ?_, ?_, ?_, ?_⟩
      · ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((h | h) | (h | h))
          · rw [h]; exact hb
          · exact (hsub z (Or.inl h)).1
          · rw [h]; exact ha
          · exact (hsub z (Or.inr h)).1
        · intro hz
          by_cases hza : z = a
          · exact Or.inr (Or.inl hza)
          · by_cases hzb : z = b
            · exact Or.inl (Or.inl hzb)
            · have h0 : z ∈ (M.erase a).erase b :=
                Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, hz⟩⟩
              rw [← hU] at h0
              rcases Finset.mem_union.1 h0 with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
      · rw [Finset.disjoint_left]
        intro z hz hz'
        simp only [Finset.mem_insert] at hz hz'
        rcases hz with h | h <;> rcases hz' with h' | h'
        · omega
        · exact (hsub z (Or.inr h')).2.2 h
        · exact (hsub z (Or.inl h)).2.1 h'
        · exact Finset.disjoint_left.1 hD h h'
      · intro x hx y hy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with h | h <;> rcases hy with h' | h'
        · omega
        · have h3 := hsub y (Or.inr h')
          have := hbmax y h3.1
          have := h3.2.2
          omega
        · have h3 := hsub x (Or.inl h)
          have := hamin x h3.1
          have := h3.2.1
          omega
        · exact hO x h y h'
      · rw [Finset.card_insert_of_notMem (fun h => (hsub b (Or.inl h)).2.2 rfl),
          Finset.card_insert_of_notMem (fun h => (hsub a (Or.inr h)).2.1 rfl)]
        omega

/-- Product bounds for an upper part against a lower part. -/
lemma prod_lower_le {X R : Finset ℕ} (hXR : ∀ x ∈ X, ∀ y ∈ R, y < x) (hX1 : ∀ x ∈ X, 2 ≤ x)
    (hR1 : ∀ y ∈ R, 1 ≤ y) :
    (R.card ≤ X.card → ∏ y ∈ R, y ≤ ∏ x ∈ X, x) ∧
    (R.card + 1 ≤ X.card → 2 * ∏ y ∈ R, y ≤ ∏ x ∈ X, x) := by
  rcases R.eq_empty_or_nonempty with hR | hR
  · subst hR
    simp only [Finset.prod_empty, Finset.card_empty]
    constructor
    · intro _
      have hpos : 0 < ∏ x ∈ X, x :=
        Finset.prod_pos (fun x hx => lt_of_lt_of_le (by norm_num) (hX1 x hx))
      omega
    · intro h
      obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
      have h1 : x0 ∣ ∏ x ∈ X, x := Finset.dvd_prod_of_mem _ hx0
      have h2 := Nat.le_of_dvd (Finset.prod_pos (fun x hx => by have := hX1 x hx; omega)) h1
      have := hX1 x0 hx0
      omega
  · obtain ⟨b, hb_def⟩ : ∃ b, b = R.max' hR := ⟨_, rfl⟩
    have hbR : b ∈ R := by rw [hb_def]; exact Finset.max'_mem R hR
    have hb1 : 1 ≤ b := hR1 b hbR
    have h1 : ∏ y ∈ R, y ≤ b ^ R.card :=
      Finset.prod_le_pow_card R (fun y => y) b (fun y hy => by rw [hb_def]; exact Finset.le_max' R y hy)
    have h2 : (b + 1) ^ X.card ≤ ∏ x ∈ X, x :=
      Finset.pow_card_le_prod X (fun x => x) (b + 1) (fun x hx => hXR x hx b hbR)
    have h3 : b ^ R.card ≤ (b + 1) ^ R.card := Nat.pow_le_pow_left (Nat.le_succ b) _
    constructor
    · intro hc
      have h4 : (b + 1) ^ R.card ≤ (b + 1) ^ X.card := Nat.pow_le_pow_right (by omega) hc
      omega
    · intro hc
      have h4 : (b + 1) ^ (R.card + 1) ≤ (b + 1) ^ X.card := Nat.pow_le_pow_right (by omega) hc
      have h5 : 2 * (b + 1) ^ R.card ≤ (b + 1) ^ (R.card + 1) := by
        rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega

open PQR in
set_option maxHeartbeats 2000000 in
/-- **Total collision in the class, any number of merged primes.**  `r ≡ 2 (mod 3)` prime, `M` a
finite set of primes `≡ 5 (mod 6)` each dividing `r + 1` exactly once.  Then `n = (∏ M) · r` has a
witness. -/
theorem class_total {r : ℕ} (M : Finset ℕ) (hr : r.Prime) (hr3 : r % 3 = 2)
    (hMp : ∀ x ∈ M, x.Prime) (hM6 : ∀ x ∈ M, x % 6 = 5) (hM1 : ∀ x ∈ M, x ∣ r + 1)
    (hM2 : ∀ x ∈ M, ¬ x ^ 2 ∣ r + 1) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ x ∈ M, x) * r ∣ sigma 1 (m * ((∏ x ∈ M, x) * r)) := by
  rcases M.eq_empty_or_nonempty with hM | hMne
  · subst hM
    refine ⟨1, one_pos, ?_⟩
    simp only [Finset.prod_empty, one_mul]
    rw [sigma_p hr, add_comm]
  · obtain ⟨X, R, hU, hD, hO, hC⟩ := split_half M.card M rfl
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
    -- `r + 1 = (∏ M) t` with `t = 2 u'`
    obtain ⟨t, ht⟩ : (∏ x ∈ M, x) ∣ r + 1 :=
      Finset.prod_primes_dvd (r + 1) (fun x hx => Nat.prime_iff.1 (hMp x hx)) hM1
    have hodd : Nat.Coprime 2 (∏ x ∈ M, x) := by
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      have := hM6 x hx
      exact (Nat.coprime_primes Nat.prime_two (hMp x hx)).2 (by omega)
    have hr2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨x0, hx0⟩ := hMne
      have := Nat.le_of_dvd (by norm_num) (hM1 x0 hx0)
      have := hM6 x0 hx0
      omega
    have hrodd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left hr2
    have h2t : 2 ∣ t := by
      have : 2 ∣ (∏ x ∈ M, x) * t := by rw [← ht]; omega
      exact hodd.dvd_of_dvd_mul_left this
    obtain ⟨u', rfl⟩ := h2t
    have hyt : ∀ y ∈ M, ¬ y ∣ 2 * u' := by
      intro y hy hd
      apply hM2 y hy
      rw [ht, ← Finset.mul_prod_erase M (fun z => z) hy, pow_two]
      obtain ⟨v, hv⟩ := hd
      exact ⟨(∏ z ∈ M.erase y, z) * v, by rw [hv]; ring⟩
    have hu : r + 1 = 2 * ((∏ y ∈ R, y) * ((∏ x ∈ X, x) * u')) := by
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
    have e : (∏ y ∈ R, y) * (∏ x ∈ X, x) * r = (∏ x ∈ M, x) * r := by rw [hprod]; ring
    rcases hC with hC | hC
    · have := class_switch_even (r := r) (u := (∏ x ∈ X, x) * u') X R hr hr3
        (fun x hx => hMp x (hXM x hx)) (fun y hy => hMp y (hRM y hy))
        (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu
        (dvd_mul_right _ _) hRu (by omega) hXne (hbounds.1 (by omega))
      rwa [e] at this
    · have := class_switch (r := r) (u := (∏ x ∈ X, x) * u') X R hr hr3
        (fun x hx => hMp x (hXM x hx)) (fun y hy => hMp y (hRM y hy))
        (fun x hx => hM6 x (hXM x hx)) (fun y hy => hM6 y (hRM y hy)) hO hu
        (dvd_mul_right _ _) hRu (by omega) (hbounds.2 (by omega))
      rwa [e] at this

end A248008

#print axioms A248008.class_total
