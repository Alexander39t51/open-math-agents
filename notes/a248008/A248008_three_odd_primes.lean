import PQRCore

/-!
# A248008 for `n = p q r`, three distinct odd primes

`a248008_three_odd_primes`: for odd primes `p < q < r`, `n = p q r` has a witness, unless one of
three triple coincidences holds:

* `R1`: `q ∣ r + 1`, `p² ∣ q² + q + 1`, `r ∣ p² + p + 1`;
* `R2`: `p ∣ q + 1`, `r ∣ p² + p + 1`, `q² ∣ r² + r + 1`;
* `R3`: `p ∣ r + 1`, `q ∣ p² + p + 1`, `r ∣ q² + q + 1`.

No residue condition on the primes.  The proof is a case analysis on the first-order collisions
`a : p ∣ q + 1`, `b : p ∣ r + 1`, `c : q ∣ r + 1`, each leaf being one of the cross-certificate
pigeonholes of `PQRCore`.
-/

open ArithmeticFunction

namespace A248008
namespace PQR

lemma dvd_half {x y u : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hu : y + 1 = 2 * u) (h : x ∣ y + 1) :
    x ∣ u := by
  rw [hu] at h
  exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hx Nat.prime_two).2 hx2) h

lemma ndvd_half {x y u : ℕ} (hu : y + 1 = 2 * u) (hyx : y ≤ x) (hx3 : 3 ≤ x) : ¬ x ∣ u := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

set_option maxHeartbeats 1600000 in
/-- **Every odd `n = p q r`** outside the three triple coincidences has a witness. -/
theorem a248008_three_odd_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r)
    (hR1 : ¬ (q ∣ r + 1 ∧ p ^ 2 ∣ q ^ 2 + q + 1 ∧ r ∣ p ^ 2 + p + 1))
    (hR2 : ¬ (p ∣ q + 1 ∧ r ∣ p ^ 2 + p + 1 ∧ q ^ 2 ∣ r ^ 2 + r + 1))
    (hR3 : ¬ (p ∣ r + 1 ∧ q ∣ p ^ 2 + p + 1 ∧ r ∣ q ^ 2 + q + 1)) :
    ∃ m : ℕ, 0 < m ∧ m + p * q * r ∣ sigma 1 (m * (p * q * r)) := by
  have hp2' := hp.two_le
  have hpo : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hq2 : q ≠ 2 := by omega
  have hr2 : r ≠ 2 := by omega
  have hqo : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
  have hro : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left hr2
  have hp3 : 3 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hr7 : 7 ≤ r := by omega
  have hpqn : p ≠ q := by omega
  have hprn : p ≠ r := by omega
  have hqrn : q ≠ r := by omega
  obtain ⟨up, hup⟩ : ∃ u, p + 1 = 2 * u := ⟨(p + 1) / 2, by omega⟩
  obtain ⟨uq, huq⟩ : ∃ u, q + 1 = 2 * u := ⟨(q + 1) / 2, by omega⟩
  obtain ⟨ur, hur⟩ : ∃ u, r + 1 = 2 * u := ⟨(r + 1) / 2, by omega⟩
  -- standing non-divisibilities
  have r_up : ¬ r ∣ up := ndvd_half hup (by omega) (by omega)
  have r_uq : ¬ r ∣ uq := ndvd_half huq hqr.le (by omega)
  have r_ur : ¬ r ∣ ur := ndvd_half hur le_rfl (by omega)
  have q_uq : ¬ q ∣ uq := ndvd_half huq le_rfl (by omega)
  have p_up : ¬ p ∣ up := ndvd_half hup le_rfl hp3
  have pp := not_dvd_succ_self hp.two_le
  have qq := not_dvd_succ_self hq.two_le
  have rr := not_dvd_succ_self hr.two_le
  have q_p1 : ¬ q ∣ p + 1 := F1 hpo hqo hpq
  have r_p1 : ¬ r ∣ p + 1 := F1 hpo hro (by omega)
  have r_q1 : ¬ r ∣ q + 1 := F1 hqo hro hqr
  by_cases c : q ∣ r + 1
  · -- `q` is merged
    have r_sq : ¬ r ∣ q ^ 2 + q + 1 := L1 hq hr (by omega) hqr c
    by_cases hpS : p ∣ (q ^ 2 + q + 1) * (r + 1)
    · by_cases h2 : p ^ 2 ∣ (q ^ 2 + q + 1) * (r + 1)
      · have r_sp : ¬ r ∣ p ^ 2 + p + 1 := by
          by_cases b : p ∣ r + 1
          · exact L1 hp hr hp3 (by omega) b
          · intro h
            exact hR1 ⟨c, (Nat.Coprime.pow_left 2 (cop hp b)).dvd_of_dvd_mul_right h2, h⟩
        exact ekv_kkv hp hq hr hpq hprn hqrn h2 c r_sq r_sp q_p1
      · obtain ⟨T, hT⟩ := hpS
        have heT : ¬ p ∣ T := fun h => h2 (by rw [hT, pow_two]; exact Nat.mul_dvd_mul_left p h)
        exact ekv_vkv hp hq hr hpq hprn hqrn hT heT c r_sq r_p1
    · have p_sq : ¬ p ∣ q ^ 2 + q + 1 := fun h => hpS (h.mul_right _)
      have p_r1 : ¬ p ∣ r + 1 := fun h => hpS (h.mul_left _)
      have := kvv (x := q) (y := p) (z := r) (u := up) hq hp hr (Ne.symm hpqn) hqrn hprn hp2 hr2
        hup (c.mul_left up)
        (ndvd_mul hp p_sq (ndvd_mul hp p_up p_r1))
        (ndvd_mul hr r_sq (ndvd_mul hr r_up rr))
      rwa [show q * (p * r) = p * q * r by ring] at this
  · by_cases a : p ∣ q + 1
    · have q_sp : ¬ q ∣ p ^ 2 + p + 1 := L1 hp hq hp3 hpq a
      have p_uq : p ∣ uq := dvd_half hp hp2 huq a
      by_cases hrs : r ∣ p ^ 2 + p + 1
      · -- then `p ∤ r + 1` by L1; `K = {p, r}`, `V = {q}`
        have hr3 : r ≠ 3 := by omega
        obtain ⟨t0, ht0⟩ := three_dvd_s2 hr hr3 hrs
        by_cases hp3' : p = 3
        · subst hp3'
          have h13 : r = 13 :=
            (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (by simpa using hrs)
          subst h13
          have hq' : q = 5 ∨ q = 11 := by
            have h13 : q < 13 := hqr
            interval_cases q <;>
              first | (left; rfl) | (right; rfl) | omega | exact absurd hq (by norm_num)
          rcases hq' with rfl | rfl
          · have h := kkv2sat (x := 3) (y := 13) (z := 5) (G := 7137) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            rwa [show 3 * 13 * 5 = 3 * 5 * 13 by norm_num] at h
          · have h := kkv2sat (x := 3) (y := 13) (z := 11) (G := 14274) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            rwa [show 3 * 13 * 11 = 3 * 11 * 13 by norm_num] at h
        · have hp5 : 5 ≤ p := by omega
          -- `3 t ∣ σ(r²)` with `q ∤ t` and `σ(r²) ≤ q · 3t`
          obtain ⟨t, htd, hqt, hsz⟩ : ∃ t, 3 * t ∣ r ^ 2 + r + 1 ∧ ¬ q ∣ t ∧
              r ^ 2 + r + 1 ≤ q * (3 * t) := by
            by_cases hqs : q ∣ r ^ 2 + r + 1
            · obtain ⟨T, hT⟩ := hqs
              have hqT : ¬ q ∣ T := fun h =>
                hR2 ⟨a, hrs, by rw [hT, pow_two]; exact Nat.mul_dvd_mul_left q h⟩
              have h3T : 3 ∣ T := by
                have h3 : 3 ∣ q * T := by rw [← hT, ht0]; exact dvd_mul_right 3 t0
                exact Nat.Coprime.dvd_of_dvd_mul_left
                  ((Nat.coprime_primes Nat.prime_three hq).2 (by omega)) h3
              obtain ⟨t, rfl⟩ := h3T
              exact ⟨t, ⟨q, by rw [hT]; ring⟩, fun h => hqT (h.mul_left 3), by rw [hT]⟩
            · refine ⟨t0, dvd_of_eq ht0.symm, fun h => hqs (by rw [ht0]; exact h.mul_left 3), ?_⟩
              rw [ht0]
              exact Nat.le_mul_of_pos_left _ hq.pos
          have h3q : 3 * q ≤ p * r := by
            have := Nat.mul_le_mul hp5 hqr.le
            omega
          have hpt : r < p * t := by
            have e : r * (p * r) + (p * r + p) = p * (r ^ 2 + r + 1) := by ring
            have h1 : r * (3 * q) ≤ r * (p * r) := Nat.mul_le_mul_left r h3q
            have h2 : p * (r ^ 2 + r + 1) ≤ p * (q * (3 * t)) := Nat.mul_le_mul_left p hsz
            have e2 : p * (q * (3 * t)) = (p * t) * (3 * q) := by ring
            have h3 : r * (3 * q) < (p * t) * (3 * q) := by
              rw [← e2]; have := hp.pos; omega
            exact Nat.lt_of_mul_lt_mul_right h3
          have hlt : p * r * q < 2 * ((p ^ 2 + p + 1) * t * uq) := by
            have h1 : p * r ≤ (p ^ 2 + p + 1) * t := by
              have h2 : p * r ≤ p * (p * t) := Nat.mul_le_mul_left p hpt.le
              have h3 : p * (p * t) ≤ (p ^ 2 + p + 1) * t := by nlinarith
              exact le_trans h2 h3
            have ht_pos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hpt)
            have h4 := mul_lt' h1 (Nat.lt_succ_self q) (Nat.mul_pos (by positivity) ht_pos)
            have e : 2 * ((p ^ 2 + p + 1) * t * uq) = (p ^ 2 + p + 1) * t * (q + 1) := by
              rw [huq]; ring
            rw [e]; exact h4
          have h := kkv3 (x := p) (y := r) (z := q) (G := (p ^ 2 + p + 1) * t * uq) hp hr hq hp5
            (by omega) hq5 hprn hpqn (Ne.symm hqrn)
            (by
              have e : 6 * ((p ^ 2 + p + 1) * t * uq) = (p ^ 2 + p + 1) * (3 * t) * (2 * uq) := by
                ring
              rw [e, ← huq]
              exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ htd) _)
            (p_uq.mul_left _) ((hrs.mul_right t).mul_right uq)
            (ndvd_mul hq (ndvd_mul hq q_sp hqt) q_uq) hlt
          rwa [show p * r * q = p * q * r by ring] at h
      · by_cases b : p ∣ r + 1
        · have r_sp : ¬ r ∣ p ^ 2 + p + 1 := hrs
          have := kvv (x := p) (y := q) (z := r) (u := uq) hp hq hr hpqn hprn hqrn hq2 hr2 huq
            (b.mul_left uq)
            (ndvd_mul hq q_sp (ndvd_mul hq q_uq c))
            (ndvd_mul hr r_sp (ndvd_mul hr r_uq rr))
          rwa [show p * (q * r) = p * q * r by ring] at this
        · have := kvv (x := p) (y := q) (z := r) (u := uq) hp hq hr hpqn hprn hqrn hq2 hr2 huq
            (p_uq.mul_right _)
            (ndvd_mul hq q_sp (ndvd_mul hq q_uq c))
            (ndvd_mul hr hrs (ndvd_mul hr r_uq rr))
          rwa [show p * (q * r) = p * q * r by ring] at this
    · by_cases b : p ∣ r + 1
      · have r_sp : ¬ r ∣ p ^ 2 + p + 1 := L1 hp hr hp3 (by omega) b
        have p_ur : p ∣ ur := dvd_half hp hp2 hur b
        by_cases hqs : q ∣ p ^ 2 + p + 1
        · have r_sq : ¬ r ∣ q ^ 2 + q + 1 := fun h => hR3 ⟨b, hqs, h⟩
          by_cases hp3' : p = 3
          · subst hp3'
            have h13 : q = 13 :=
              (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (by simpa using hqs)
            subst h13
            obtain ⟨k, hk⟩ := p_ur
            have r183 : ¬ r ∣ 183 := by
              have e : (13 : ℕ) ^ 2 + 13 + 1 = 183 := by norm_num
              rw [e] at r_sq; exact r_sq
            have r13 : ¬ r ∣ 13 := ndvd_prime hr (by norm_num) (by omega)
            exact kkv2sat (x := 3) (y := 13) (z := r) (G := 13 * 183 * ur) (by norm_num)
              (by norm_num) hr hr2 (by norm_num) (by omega) (by omega)
              (by rw [hur]; exact ⟨1, by ring⟩)
              ⟨793 * k, by rw [hk]; ring⟩ ⟨183 * ur, by ring⟩
              (ndvd_mul hr (ndvd_mul hr r13 r183) r_ur) (by omega)
          · have hp5 : 5 ≤ p := by omega
            obtain ⟨t, ht⟩ := three_dvd_s2 hq (by omega) hqs
            have hqt : q ≤ t := by
              have h5 : 5 * q ≤ q * q := Nat.mul_le_mul_right q hq5
              have e : q ^ 2 = q * q := pow_two q
              omega
            have r_t : ¬ r ∣ t := fun h => r_sq (by rw [ht]; exact h.mul_left 3)
            have hlt : p * q * r < 2 * ((p ^ 2 + p + 1) * t * ur) := by
              have h1 : p * q ≤ (p ^ 2 + p + 1) * t :=
                Nat.mul_le_mul (by nlinarith) hqt
              have ht_pos : 0 < t := by omega
              have h4 := mul_lt' h1 (Nat.lt_succ_self r) (Nat.mul_pos (by positivity) ht_pos)
              have e : 2 * ((p ^ 2 + p + 1) * t * ur) = (p ^ 2 + p + 1) * t * (r + 1) := by
                rw [hur]; ring
              rw [e]; exact h4
            exact kkv3 (x := p) (y := q) (z := r) (G := (p ^ 2 + p + 1) * t * ur) hp hq hr hp5 hq5
              (by omega) hpqn hprn hqrn
              (dvd_of_eq (by rw [ht, hur]; ring))
              (p_ur.mul_left _) ((hqs.mul_right t).mul_right ur)
              (ndvd_mul hr (ndvd_mul hr r_sp r_t) r_ur) hlt
        · have := kvv (x := p) (y := q) (z := r) (u := uq) hp hq hr hpqn hprn hqrn hq2 hr2 huq
            (b.mul_left uq)
            (ndvd_mul hq hqs (ndvd_mul hq q_uq c))
            (ndvd_mul hr r_sp (ndvd_mul hr r_uq rr))
          rwa [show p * (q * r) = p * q * r by ring] at this
      · -- no collision: Lemma A
        have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpqn
        have cpqr : Nat.Coprime (p * q) r :=
          Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hprn)
            ((Nat.coprime_primes hq hr).2 hqrn)
        have hs : sigma 1 (p * q * r) = (p + 1) * (q + 1) * (r + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime cpqr, sigma_two hp hq hpqn, sigma_p hr]
        have hpos : 0 < p * q * r := by positivity
        have hbig : 3 * 5 * 7 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) hr7
        have hres := saturated_merge (K := 1) (V := p * q * r) one_pos hpos (by omega)
          (Nat.coprime_one_left _)
          (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')
          (by
            have h1 : sigma 1 (1 ^ 2) = 1 := by simp
            rw [h1, one_mul, hs]
            refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
            · exact cop hp (ndvd_mul hp (ndvd_mul hp pp a) b)
            · exact cop hq (ndvd_mul hq (ndvd_mul hq q_p1 qq) c)
            · exact cop hr (ndvd_mul hr (ndvd_mul hr r_p1 r_q1) rr))
        obtain ⟨m, hm0, hm⟩ := hres
        refine ⟨m, hm0, ?_⟩
        rw [one_mul] at hm; exact hm

end PQR
end A248008

#print axioms A248008.PQR.a248008_three_odd_primes
