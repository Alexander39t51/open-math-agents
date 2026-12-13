import PigeonSat

/-!
# A248008: the deterministic step of the density estimate (`DENSITY_ONE.md`, Part II, Step 2)

`n = (∏_{p ∈ S ∪ TK} p^(e p)) · ∏_{q ∈ U ∪ G} q` with

* `S`: primes `≤ y` (the set contains 2; exponents `e p ≥ 0`),
* `TK`, `U`: primes in `(y, z]`, exponent 1; those of `TK` divide `A = ∏_{q ∈ G} (q + 1)`,
  those of `U` do not,
* `G`: primes `> z`, exponent 1.

If `y ≤ z`, (B3) `|TK| ≤ R`, `2^R ≤ y`; (B4) every `p ∈ S` divides `q + 1` for at least `e p + R + 1`
primes `q ∈ G`; (B5) no `q ∈ G` divides `q' + 1`, `q' ∈ G`; (B6) no `q ∈ U ∪ G` divides
`σ(p^(2 e p))`, `p ∈ S ∪ TK`; (B7) no `u ∈ U` divides `u' + 1`, `u' ∈ U`: then `n` has a witness.
-/

open ArithmeticFunction

namespace A248008

lemma coprime_pow_prod_pow {s : Finset ℕ} {f : ℕ → ℕ} {a j : ℕ} (ha : a.Prime)
    (hs : ∀ p ∈ s, p.Prime) (has : a ∉ s) : Nat.Coprime (a ^ j) (∏ p ∈ s, p ^ f p) := by
  refine Nat.Coprime.prod_right (fun p hp => ?_)
  have hne : a ≠ p := fun h => has (h ▸ hp)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes ha (hs p hp)).2 hne)

lemma prod_pow_dvd' {A : Finset ℕ} {f : ℕ → ℕ} {N : ℕ} (hA : ∀ p ∈ A, p.Prime)
    (h : ∀ p ∈ A, p ^ f p ∣ N) : ∏ p ∈ A, p ^ f p ∣ N := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (coprime_pow_prod_pow (hA a (Finset.mem_insert_self a s)) hs has)
      (h a (Finset.mem_insert_self a s))
      (ih hs (fun p hp => h p (Finset.mem_insert_of_mem hp)))

lemma sigma_prod_pow' {A : Finset ℕ} {f : ℕ → ℕ} (hA : ∀ p ∈ A, p.Prime) :
    sigma 1 (∏ p ∈ A, p ^ f p) = ∏ p ∈ A, sigma 1 (p ^ f p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert has, Finset.prod_insert has,
      isMultiplicative_sigma.map_mul_of_coprime
        (coprime_pow_prod_pow (hA a (Finset.mem_insert_self a s)) hs has), ih hs]

lemma prod_pow_add_single {A : Finset ℕ} {f : ℕ → ℕ} {a : ℕ} (ha : a ∈ A) (j : ℕ) :
    ∏ p ∈ A, p ^ (f p + if p = a then j else 0) = (∏ p ∈ A, p ^ f p) * a ^ j := by
  classical
  have h1 : ∀ p ∈ A, p ^ (f p + if p = a then j else 0)
      = p ^ f p * (if p = a then p ^ j else 1) := by
    intro p _
    rw [pow_add]
    split_ifs with h <;> simp
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_ite_eq' A a (fun p => p ^ j),
    if_pos ha]

lemma prime_mem_of_dvd_prod_pow {A : Finset ℕ} {f : ℕ → ℕ} {p : ℕ} (hA : ∀ q ∈ A, q.Prime)
    (hp : p.Prime) (h : p ∣ ∏ q ∈ A, q ^ f q) : p ∈ A := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h
  have := (Nat.prime_dvd_prime_iff_eq hp (hA q hq)).1 (hp.dvd_of_dvd_pow hpq)
  exact this ▸ hq

lemma sigma_prime' {q : ℕ} (hq : q.Prime) : sigma 1 q = q + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hq
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]; omega

lemma sigma_prod_primes_succ {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime) :
    sigma 1 (∏ q ∈ A, q) = ∏ q ∈ A, (q + 1) := by
  have h := sigma_prod_pow' (f := fun _ => 1) hA
  simp only [pow_one] at h
  rw [h]
  exact Finset.prod_congr rfl (fun q hq => sigma_prime' (hA q hq))

/-- **Deterministic step of the density estimate.** -/
theorem density_step (S TK U G : Finset ℕ) (e : ℕ → ℕ) (y z R : ℕ)
    (hyz : y ≤ z) (hR : 2 ^ R ≤ y) (h2S : 2 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y)
    (hTK : ∀ u ∈ TK, u.Prime ∧ y < u ∧ u ≤ z ∧ e u = 1 ∧ u ∣ ∏ q ∈ G, (q + 1))
    (hU : ∀ u ∈ U, u.Prime ∧ y < u ∧ u ≤ z ∧ ¬ u ∣ ∏ q ∈ G, (q + 1))
    (hG : ∀ q ∈ G, q.Prime ∧ z < q)
    (B3 : TK.card ≤ R)
    (B4 : ∀ p ∈ S, e p + R + 1 ≤ (G.filter (fun q => p ∣ q + 1)).card)
    (B5 : ∀ q ∈ G, ∀ q' ∈ G, ¬ q ∣ q' + 1)
    (B6 : ∀ q ∈ U ∪ G, ∀ p ∈ S ∪ TK, ¬ q ∣ sigma 1 (p ^ (2 * e p)))
    (B7 : ∀ u ∈ U, ∀ u' ∈ U, ¬ u ∣ u' + 1) :
    ∃ m : ℕ, 0 < m ∧ m + (∏ p ∈ S ∪ TK, p ^ e p) * (∏ q ∈ U ∪ G, q) ∣
      sigma 1 (m * ((∏ p ∈ S ∪ TK, p ^ e p) * (∏ q ∈ U ∪ G, q))) := by
  classical
  set A := ∏ q ∈ G, (q + 1) with hA
  set K := ∏ p ∈ S ∪ TK, p ^ e p with hK
  set V := ∏ q ∈ U ∪ G, q with hV
  set N := sigma 1 (K ^ 2) * sigma 1 V with hN
  set X := TK.filter (fun u => ¬ u ^ 2 ∣ N) with hXdef
  have h2y : 2 ≤ y := (hS 2 h2S).2
  have hXR : X.card ≤ R := le_trans (Finset.card_filter_le _ _) B3
  have hKp : ∀ p ∈ S ∪ TK, p.Prime := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact (hS p h).1
    · exact (hTK p h).1
  have hVp : ∀ q ∈ U ∪ G, q.Prime := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · exact (hU q h).1
    · exact (hG q h).1
  have hKpos : 0 < K := Finset.prod_pos (fun p hp => pow_pos (hKp p hp).pos _)
  have hVpos : 0 < V := Finset.prod_pos (fun q hq => (hVp q hq).pos)
  have hne : ∀ p ∈ S ∪ TK, ∀ q ∈ U ∪ G, p ≠ q := by
    intro p hp q hq hpq
    subst hpq
    rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_union.1 hq with h' | h'
    · have := (hS p h).2; have := (hU p h').2.1; omega
    · have := (hS p h).2; have := (hG p h').2; omega
    · exact (hU p h').2.2.2 (hTK p h).2.2.2.2
    · have := (hTK p h).2.2.1; have := (hG p h').2; omega
  have hKV : Nat.Coprime K V :=
    Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq =>
      Nat.Coprime.pow_left _ ((Nat.coprime_primes (hKp p hp) (hVp q hq)).2 (hne p hp q hq))))
  -- the two sigma values
  have hσV : sigma 1 V = ∏ q ∈ U ∪ G, (q + 1) := sigma_prod_primes_succ hVp
  have hK2 : K ^ 2 = ∏ p ∈ S ∪ TK, p ^ (2 * e p) := by
    rw [hK, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun p _ => by rw [← pow_mul, mul_comm])
  have hσK : sigma 1 (K ^ 2) = ∏ p ∈ S ∪ TK, sigma 1 (p ^ (2 * e p)) := by
    rw [hK2]; exact sigma_prod_pow' (f := fun p => 2 * e p) hKp
  have hAN : A ∣ N := by
    have h1 : A ∣ sigma 1 V := by
      rw [hσV]
      exact Finset.prod_dvd_prod_of_subset G (U ∪ G) _ Finset.subset_union_right
    exact h1.trans (Dvd.intro_left _ rfl)
  -- prime powers dividing N
  have F1 : ∀ p ∈ S, p ^ (e p + R + 1) ∣ N := by
    intro p hp
    have hF : p ^ (G.filter (fun q => p ∣ q + 1)).card ∣ A := by
      rw [← Finset.prod_const]
      exact (Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => (Finset.mem_filter.1 hq).2)).trans
        (Finset.prod_dvd_prod_of_subset _ G _ (Finset.filter_subset _ _))
    exact ((pow_dvd_pow p (B4 p hp)).trans hF).trans hAN
  have F2 : ∀ u ∈ TK, u ^ e u ∣ N := by
    intro u hu
    rw [(hTK u hu).2.2.2.1, pow_one]
    exact (hTK u hu).2.2.2.2.trans hAN
  have h2mem : 2 ∈ S ∪ TK := Finset.mem_union_left _ h2S
  have hTK2 : ∀ u ∈ TK, u ≠ 2 := by
    intro u hu; have := (hTK u hu).2.1; omega
  have hprodK2 : ∏ p ∈ S ∪ TK, p ^ (e p + if p = 2 then X.card + 1 else 0) = K * 2 ^ (X.card + 1) :=
    prod_pow_add_single (f := e) h2mem (X.card + 1)
  have hdiv : K * 2 ^ (X.card + 1) ∣ N := by
    rw [← hprodK2]
    refine prod_pow_dvd' hKp (fun p hp => ?_)
    rcases Finset.mem_union.1 hp with h | h
    · refine (pow_dvd_pow p ?_).trans (F1 p h)
      split_ifs <;> omega
    · rw [if_neg (hTK2 p h), add_zero]; exact F2 p h
  obtain ⟨Q, hQ0⟩ := hdiv
  have hpQ : ∀ p ∈ S ∪ TK, p ≠ 2 → (p ∈ TK → p ^ 2 ∣ N) → p ∣ Q := by
    intro p hp hp2 hsq
    have hprod3 : ∏ q ∈ S ∪ TK, q ^ ((e q + if q = 2 then X.card + 1 else 0) + if q = p then 1 else 0)
        = K * 2 ^ (X.card + 1) * p := by
      rw [prod_pow_add_single (f := fun q => e q + if q = 2 then X.card + 1 else 0) hp 1,
        hprodK2, pow_one]
    have hd3 : K * 2 ^ (X.card + 1) * p ∣ K * 2 ^ (X.card + 1) * Q := by
      rw [← hQ0, ← hprod3]
      refine prod_pow_dvd' hKp (fun q hq => ?_)
      rcases Finset.mem_union.1 hq with h | h
      · refine (pow_dvd_pow q ?_).trans (F1 q h)
        split_ifs <;> omega
      · rw [if_neg (hTK2 q h), add_zero]
        by_cases hqp : q = p
        · subst hqp
          rw [if_pos rfl, (hTK q h).2.2.2.1]
          exact hsq h
        · rw [if_neg hqp, add_zero]; exact F2 q h
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hKpos (pow_pos (by norm_num) _)) hd3
  have hXmem : ∀ x ∈ X, x ∈ TK ∧ ¬ x ^ 2 ∣ N := fun x hx => Finset.mem_filter.1 hx
  have hxK : ∀ x ∈ TK, x ∣ K := by
    intro x hx
    have h := Finset.dvd_prod_of_mem (fun p => p ^ e p) (Finset.mem_union_right S hx)
    rw [(hTK x hx).2.2.2.1, pow_one] at h
    exact h
  have hQ : sigma 1 (K ^ 2) * sigma 1 V = K * (2 ^ (X.card + 1) * Q) := by
    rw [← mul_assoc]; exact hQ0
  refine pigeon_two_pow_merge X hKpos hVpos hKV hQ ?_ ?_ ?_ ?_
  · -- hprimes
    intro p hp hpK
    have hpm : p ∈ S ∪ TK := prime_mem_of_dvd_prod_pow hKp hp hpK
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    by_cases hpX : p ∈ X
    · exact Or.inr (Or.inr hpX)
    refine Or.inr (Or.inl (hpQ p hpm hp2 (fun hpT => ?_)))
    by_contra hn
    exact hpX (Finset.mem_filter.2 ⟨hpT, hn⟩)
  · -- hX
    intro x hx
    obtain ⟨hxT, hxsq⟩ := hXmem x hx
    refine ⟨(hTK x hxT).1, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      obtain ⟨d, hd⟩ := hxK x hxT
      exact hxsq ⟨d * 2 ^ (X.card + 1) * c, by rw [hQ0, hc, hd]; ring⟩
    · have h1 : 2 ^ X.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hXR
      have := (hTK x hxT).2.1
      omega
  · -- hcop
    refine Nat.Coprime.prod_right (fun q hq => ?_)
    have hqp := hVp q hq
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 ?_)
    intro hdv
    rcases (Nat.Prime.dvd_mul hqp).1 hdv with h1 | h1
    · rw [hσK] at h1
      obtain ⟨p, hp, hpq⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).1 h1
      exact B6 q hq p hp hpq
    · rw [hσV] at h1
      obtain ⟨q', hq', hqq⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).1 h1
      rcases Finset.mem_union.1 hq with hqU | hqG
      · rcases Finset.mem_union.1 hq' with h' | h'
        · exact B7 q hqU q' h' hqq
        · exact (hU q hqU).2.2.2 (hqq.trans (Finset.dvd_prod_of_mem (fun q => q + 1) h'))
      · rcases Finset.mem_union.1 hq' with h' | h'
        · have hle := Nat.le_of_dvd (Nat.succ_pos q') hqq
          have h1 := (hG q hqG).2
          have h2 := (hU q' h').2.2.1
          have h3 := (hU q' h').2.1
          rcases Nat.Prime.eq_two_or_odd (hU q' h').1 with h | h
          · omega
          · have h4 : 2 ∣ q := ⟨(q' + 1) / 2, by omega⟩
            have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hG q hqG).1).1 h4
            omega
        · exact B5 q hqG q' h' hqq
  · -- hsize
    have h2K : 2 ^ X.card ≤ K := by
      rcases Finset.eq_empty_or_nonempty X with h0 | ⟨x, hx⟩
      · rw [h0]; simp; exact hKpos
      · obtain ⟨hxT, _⟩ := hXmem x hx
        have h1 : 2 ^ X.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hXR
        have h2 := (hTK x hxT).2.1
        have h3 := Nat.le_of_dvd hKpos (hxK x hxT)
        omega
    have hKK : K * K ≤ sigma 1 (K ^ 2) := by
      have h := self_le_sigma (pow_pos hKpos 2)
      have e2 : K * K = K ^ 2 := (pow_two K).symm
      rw [e2]; exact h
    have hGne : (U ∪ G).Nonempty := by
      have hc := B4 2 h2S
      have hpos : 0 < (G.filter (fun q => 2 ∣ q + 1)).card := by omega
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
      exact ⟨q, Finset.mem_union_right U (Finset.mem_filter.1 hq).1⟩
    have hVlt : V < sigma 1 V := by
      rw [hσV]
      exact Finset.prod_lt_prod_of_nonempty (fun q hq => (hVp q hq).pos)
        (fun q _ => Nat.lt_succ_self q) hGne
    have hσpos : 0 < sigma 1 (K ^ 2) := lt_of_lt_of_le (Nat.mul_pos hKpos hKpos) hKK
    have h1 : K * 2 ^ X.card * V ≤ sigma 1 (K ^ 2) * V :=
      Nat.mul_le_mul_right V (le_trans (Nat.mul_le_mul_left K h2K) hKK)
    have h2 : sigma 1 (K ^ 2) * V < sigma 1 (K ^ 2) * sigma 1 V :=
      mul_lt_mul_of_pos_left hVlt hσpos
    have h3 : K * 2 ^ X.card * V < K * 2 ^ X.card * (2 * Q) := by
      have e1 : K * 2 ^ X.card * (2 * Q) = K * 2 ^ (X.card + 1) * Q := by ring
      rw [e1, ← hQ0]
      exact lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_left h3

end A248008

#print axioms A248008.density_step
