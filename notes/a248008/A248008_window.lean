import ClassMulti

/-!
# A248008: the window theorem

`n = 2^a K V` with `K` odd and squarefree (the merged primes), `V` odd (unmerged),
`σ(K²) σ(V) = 2^b C'` with `C'` odd, `b < a`, `K ∣ C'` and `gcd(C', V) = 1`.

For every `j ≤ b` the number `D_j = σ(2^(a+j)) · 2^j · C'` is a candidate for `m + n`
(`m` gets `2^j` and `K`).  It can fail for two reasons only:

* a prime `y` of `V` divides `σ(2^(a+j)) = 2^(a+j+1) - 1`;
* a prime `x` of `K` with `x ∥ C'` and `x ∤ σ(2^(a+j))` is *unlucky*: `x² ∣ D_j - n`.

In a window `j0 ≤ j < j0 + w` each `y` kills at most one `j` (two Mersenne numbers
`2^(a+j+1) - 1`, `2^(a+j'+1) - 1` share only primes dividing `2^|j-j'| - 1`), and each `x` is
unlucky for at most two `j`: modulo `x` the values `D_j / (x C'')` are `A t² - t` with `t = 2^j`,
`A = 2^(a+1)`, a quadratic polynomial in `t`, and `t` is injective on the window.

So if `w > ω(V) + 2 #{x ∣ K : x² ∤ C'}`, the window lies in `[0, b]`, no prime of `K V` divides
`2^i - 1` for `1 ≤ i < w`, and `2^b ≤ 4^j0 K` (size), then `n` has a witness.  This is a uniform
existence theorem for class (d) numbers (`2^a ∤ σ(odd part)`) with any number of prime factors.
-/

open ArithmeticFunction

namespace A248008

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).1 h1
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

/-- `j ↦ 2^j` is injective modulo `p` on a window of length `w` when `p ∤ 2^i - 1`, `1 ≤ i < w`. -/
lemma two_pow_window_inj {p w j0 : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hord : ∀ i : ℕ, 1 ≤ i → i < w → ¬ p ∣ 2 ^ i - 1)
    {j j' : ℕ} (hj : j0 ≤ j) (hj' : j0 ≤ j') (hjw : j < j0 + w) (hjw' : j' < j0 + w)
    (h : (2 : ZMod p) ^ j = 2 ^ j') : j = j' := by
  have h2 := two_ne_zero_zmod (p := p) hp2
  have key : ∀ u v : ℕ, u < v → v - u < w → (2 : ZMod p) ^ u = 2 ^ v → False := by
    intro u v huv hw he
    have e1 : (2 : ZMod p) ^ v = 2 ^ u * 2 ^ (v - u) := by
      rw [← pow_add]; congr 1; omega
    rw [e1] at he
    have h3 : (2 : ZMod p) ^ u ≠ 0 := pow_ne_zero _ h2
    have e2 : (2 : ZMod p) ^ (v - u) = 1 := by
      have h4 : (2 : ZMod p) ^ u * 1 = 2 ^ u * 2 ^ (v - u) := by rw [mul_one]; exact he
      exact (mul_left_cancel₀ h3 h4).symm
    have e3 : ((2 ^ (v - u) - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, e2, sub_self]
    exact hord (v - u) (by omega) hw ((ZMod.natCast_eq_zero_iff _ _).1 e3)
  rcases lt_trichotomy j j' with h1 | h1 | h1
  · exact (key j j' h1 (by omega) h).elim
  · exact h1
  · exact (key j' j h1 (by omega) h.symm).elim

/-- A quadratic `A t² - t` takes each value at most twice. -/
lemma quad_three {F : Type*} [Field F] {A c t1 t2 t3 : F} (hA : A ≠ 0)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e1 : A * t1 ^ 2 - t1 = c) (e2 : A * t2 ^ 2 - t2 = c) (e3 : A * t3 ^ 2 - t3 = c) : False := by
  have a12 : A * (t1 + t2) = 1 := by
    have h : (t1 - t2) * (A * (t1 + t2) - 1) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) h12
    · linear_combination h
  have a13 : A * (t1 + t3) = 1 := by
    have h : (t1 - t3) * (A * (t1 + t3) - 1) = 0 := by linear_combination e1 - e3
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) h13
    · linear_combination h
  have hx : A * (t2 - t3) = 0 := by linear_combination a12 - a13
  rcases mul_eq_zero.1 hx with h5 | h5
  · exact hA h5
  · exact h23 (sub_eq_zero.1 h5)

/-- **Window theorem.** -/
theorem window {a b K V C' w j0 : ℕ} (hK : Squarefree K) (hK2 : ¬ 2 ∣ K) (hV2 : ¬ 2 ∣ V)
    (hV : 0 < V) (hKV : Nat.Coprime K V)
    (hC : sigma 1 (K * K) * sigma 1 V = 2 ^ b * C') (hC2 : ¬ 2 ∣ C')
    (hKC : K ∣ C') (hVC : Nat.Coprime C' V)
    (hba : b < a) (hwin : j0 + w ≤ b + 1)
    (hsize : 2 ^ b ≤ 2 ^ (2 * j0) * K)
    (hord : ∀ p : ℕ, p.Prime → p ∣ K * V → ∀ i : ℕ, 1 ≤ i → i < w → ¬ p ∣ 2 ^ i - 1)
    (hcount : V.primeFactors.card + 2 * (K.primeFactors.filter (fun x => ¬ x ^ 2 ∣ C')).card < w) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ^ a * K * V ∣ sigma 1 (m * (2 ^ a * K * V)) := by
  classical
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK.ne_zero
  have hCpos : 0 < C' := Nat.pos_of_ne_zero (fun h => hC2 (h ▸ dvd_zero 2))
  have hT : ∀ j : ℕ, sigma 1 (2 ^ (a + j)) + 1 = 2 ^ (a + j + 1) := by
    intro j
    have h := sigma_prime_pow_pred Nat.prime_two (a + j)
    rw [show (2 : ℕ) - 1 = 1 from rfl, mul_one] at h
    exact h
  have hTz : ∀ (p : ℕ) (j : ℕ), ((sigma 1 (2 ^ (a + j)) : ℕ) : ZMod p) = 2 ^ (a + j + 1) - 1 := by
    intro p j
    have h := congrArg (Nat.cast : ℕ → ZMod p) (hT j)
    push_cast at h
    linear_combination h
  -- size, for every j ≥ j0
  have hsz : ∀ j : ℕ, j0 ≤ j → 2 ^ a * K * V < sigma 1 (2 ^ (a + j)) * (2 ^ j * C') := by
    intro j hj
    have h1 : K * K * V ≤ 2 ^ b * C' := by
      rw [← hC]
      exact Nat.mul_le_mul (self_le_sigma (Nat.mul_pos hKpos hKpos)) (self_le_sigma hV)
    have h2 : 2 ^ (a + j) < sigma 1 (2 ^ (a + j)) := by
      have h3 : 2 ≤ 2 ^ (a + j) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (a + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 := hT j
      rw [pow_succ] at h4
      omega
    have h5 : 2 ^ (2 * j0) ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 0 < 2 ^ j * (2 ^ b * C') := Nat.mul_pos (pow_pos (by norm_num) _)
      (Nat.mul_pos (pow_pos (by norm_num) _) hCpos)
    have h7 : 2 ^ b * (2 ^ a * K * V) < 2 ^ b * (sigma 1 (2 ^ (a + j)) * (2 ^ j * C')) := by
      calc 2 ^ b * (2 ^ a * K * V) ≤ (2 ^ (2 * j0) * K) * (2 ^ a * K * V) :=
            Nat.mul_le_mul_right _ hsize
        _ ≤ (2 ^ (2 * j) * K) * (2 ^ a * K * V) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)
        _ = 2 ^ (a + j) * 2 ^ j * (K * K * V) := by ring
        _ ≤ 2 ^ (a + j) * 2 ^ j * (2 ^ b * C') := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (a + j) * (2 ^ j * (2 ^ b * C')) := by ring
        _ < sigma 1 (2 ^ (a + j)) * (2 ^ j * (2 ^ b * C')) := Nat.mul_lt_mul_of_pos_right h2 h6
        _ = 2 ^ b * (sigma 1 (2 ^ (a + j)) * (2 ^ j * C')) := by ring
    exact Nat.lt_of_mul_lt_mul_left h7
  set n := 2 ^ a * K * V with hn
  set J := Finset.Ico j0 (j0 + w) with hJ
  set X := K.primeFactors.filter (fun x => ¬ x ^ 2 ∣ C') with hX
  let BV : ℕ → Finset ℕ := fun y => J.filter (fun j => y ∣ sigma 1 (2 ^ (a + j)))
  let BX : ℕ → Finset ℕ := fun x => J.filter (fun j => ¬ x ∣ sigma 1 (2 ^ (a + j)) ∧
    K * x ∣ sigma 1 (2 ^ (a + j)) * (2 ^ j * C') - n)
  have hJmem : ∀ j : ℕ, j ∈ J ↔ j0 ≤ j ∧ j < j0 + w := fun j => Finset.mem_Ico
  -- a prime of V kills at most one j
  have hBV : ∀ y ∈ V.primeFactors, (BV y).card ≤ 1 := by
    intro y hy
    have hyp := Nat.prime_of_mem_primeFactors hy
    have hyV := Nat.dvd_of_mem_primeFactors hy
    have : Fact y.Prime := Fact.mk hyp
    have hy2 : y ≠ 2 := fun h => hV2 (h ▸ hyV)
    have h2 := two_ne_zero_zmod (p := y) hy2
    rw [Finset.card_le_one]
    intro j hj j' hj'
    obtain ⟨hjJ, hjd⟩ := Finset.mem_filter.1 hj
    obtain ⟨hjJ', hjd'⟩ := Finset.mem_filter.1 hj'
    have c1 : (2 : ZMod y) ^ (a + j + 1) = 1 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).2 hjd
      rw [hTz y j] at h
      linear_combination h
    have c2 : (2 : ZMod y) ^ (a + j' + 1) = 1 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).2 hjd'
      rw [hTz y j'] at h
      linear_combination h
    have c3 : (2 : ZMod y) ^ (a + 1) * 2 ^ j = 2 ^ (a + 1) * 2 ^ j' := by
      rw [← pow_add, ← pow_add, show a + 1 + j = a + j + 1 by ring,
        show a + 1 + j' = a + j' + 1 by ring, c1, c2]
    have c4 := mul_left_cancel₀ (pow_ne_zero (a + 1) h2) c3
    exact two_pow_window_inj hy2 (hord y hyp (Dvd.dvd.mul_left hyV K))
      ((hJmem j).1 hjJ).1 ((hJmem j').1 hjJ').1 ((hJmem j).1 hjJ).2 ((hJmem j').1 hjJ').2 c4
  -- a critical prime of K is unlucky for at most two j
  have hBX : ∀ x ∈ X, (BX x).card ≤ 2 := by
    intro x hx
    obtain ⟨hxK, hxsq⟩ := Finset.mem_filter.1 hx
    have hxp := Nat.prime_of_mem_primeFactors hxK
    have hxdK := Nat.dvd_of_mem_primeFactors hxK
    have : Fact x.Prime := Fact.mk hxp
    have hx2 : x ≠ 2 := fun h => hK2 (h ▸ hxdK)
    have h2 := two_ne_zero_zmod (p := x) hx2
    obtain ⟨K1, hK1⟩ := hxdK
    obtain ⟨C'', hC''⟩ := Dvd.dvd.trans (Dvd.intro K1 hK1.symm) hKC
    have hxC'' : ¬ x ∣ C'' := by
      intro h
      obtain ⟨r, hr⟩ := h
      exact hxsq ⟨r, by rw [hC'', hr]; ring⟩
    have hC0 : (C'' : ZMod x) ≠ 0 := fun h => hxC'' ((ZMod.natCast_eq_zero_iff _ _).1 h)
    have val : ∀ j ∈ BX x, (2 : ZMod x) ^ (a + 1) * ((2 : ZMod x) ^ j) ^ 2 - (2 : ZMod x) ^ j
        = ((2 ^ a * K1 * V : ℕ) : ZMod x) * (C'' : ZMod x)⁻¹ := by
      intro j hj
      obtain ⟨hjJ, -, hdiv⟩ := Finset.mem_filter.1 hj
      have hlt := hsz j ((hJmem j).1 hjJ).1
      have eD : sigma 1 (2 ^ (a + j)) * (2 ^ j * C') = x * (sigma 1 (2 ^ (a + j)) * 2 ^ j * C'') := by
        rw [hC'']; ring
      have eN : n = x * (2 ^ a * K1 * V) := by rw [hn, hK1]; ring
      have h1 : x * x ∣ x * (sigma 1 (2 ^ (a + j)) * 2 ^ j * C'') - x * (2 ^ a * K1 * V) := by
        rw [← eD, ← eN]
        exact Dvd.dvd.trans ⟨K1, by rw [hK1]; ring⟩ hdiv
      rw [← Nat.mul_sub] at h1
      have h3 : x ∣ sigma 1 (2 ^ (a + j)) * 2 ^ j * C'' - 2 ^ a * K1 * V :=
        Nat.dvd_of_mul_dvd_mul_left hxp.pos h1
      have hle : 2 ^ a * K1 * V ≤ sigma 1 (2 ^ (a + j)) * 2 ^ j * C'' := by
        have h4 := hlt
        rw [eD, eN] at h4
        exact (Nat.lt_of_mul_lt_mul_left h4).le
      have h5 : ((sigma 1 (2 ^ (a + j)) * 2 ^ j * C'' : ℕ) : ZMod x)
          = ((2 ^ a * K1 * V : ℕ) : ZMod x) :=
        ((ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.modEq_iff_dvd' hle).2 h3)).symm
      have h6 : ((2 : ZMod x) ^ (a + 1) * ((2 : ZMod x) ^ j) ^ 2 - (2 : ZMod x) ^ j) * (C'' : ZMod x)
          = ((2 ^ a * K1 * V : ℕ) : ZMod x) := by
        rw [← h5, Nat.cast_mul, Nat.cast_mul, hTz x j]
        push_cast
        ring
      exact (eq_mul_inv_iff_mul_eq₀ hC0).2 h6
    by_contra hgt
    have hgt' : 2 < (BX x).card := by omega
    obtain ⟨j1, j2, j3, m1, m2, m3, n12, n13, n23⟩ := Finset.two_lt_card_iff.1 hgt'
    have inj : ∀ j ∈ BX x, ∀ j' ∈ BX x, j ≠ j' → (2 : ZMod x) ^ j ≠ 2 ^ j' := by
      intro j hj j' hj' hne he
      have hjJ := (Finset.mem_filter.1 hj).1
      have hjJ' := (Finset.mem_filter.1 hj').1
      exact hne (two_pow_window_inj hx2 (hord x hxp (Dvd.dvd.mul_right (Dvd.intro K1 hK1.symm) V))
        ((hJmem j).1 hjJ).1 ((hJmem j').1 hjJ').1 ((hJmem j).1 hjJ).2 ((hJmem j').1 hjJ').2 he)
    exact quad_three (pow_ne_zero (a + 1) h2) (inj j1 m1 j2 m2 n12) (inj j1 m1 j3 m3 n13)
      (inj j2 m2 j3 m3 n23)
      (val j1 m1) (val j2 m2) (val j3 m3)
  -- a good j exists
  have hunion : ((V.primeFactors.biUnion BV) ∪ (X.biUnion BX)).card < J.card := by
    have e1 : (V.primeFactors.biUnion BV).card ≤ V.primeFactors.card * 1 :=
      (Finset.card_biUnion_le).trans (by
        have := Finset.sum_le_card_nsmul V.primeFactors (fun y => (BV y).card) 1 hBV
        simpa using this)
    have e2 : (X.biUnion BX).card ≤ X.card * 2 :=
      (Finset.card_biUnion_le).trans (by
        have := Finset.sum_le_card_nsmul X (fun x => (BX x).card) 2 hBX
        simpa using this)
    have e3 : J.card = w := by rw [hJ, Nat.card_Ico]; omega
    have e4 := Finset.card_union_le (V.primeFactors.biUnion BV) (X.biUnion BX)
    omega
  obtain ⟨j, hjJ, hjnot⟩ : ∃ j ∈ J, j ∉ (V.primeFactors.biUnion BV) ∪ (X.biUnion BX) := by
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.card_le_card (fun j hj => hcon j hj)) (not_le.2 hunion)
  have hj0 : j0 ≤ j := ((hJmem j).1 hjJ).1
  have hjb : j ≤ b := by have := ((hJmem j).1 hjJ).2; omega
  have hnotV : ∀ y ∈ V.primeFactors, ¬ y ∣ sigma 1 (2 ^ (a + j)) := by
    intro y hy hd
    exact hjnot (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨hjJ, hd⟩⟩))
  have hnotX : ∀ x ∈ X, ¬ x ∣ sigma 1 (2 ^ (a + j)) →
      ¬ K * x ∣ sigma 1 (2 ^ (a + j)) * (2 ^ j * C') - n := by
    intro x hx h1 h2
    exact hjnot (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨hjJ, h1, h2⟩⟩))
  have en : 1 * 2 ^ a * (K * 1) * V = n := by rw [hn]; ring
  have eterm : (1 : ℕ) * ((2 - 1) * (1 * 2 ^ a * (K * 1) * V)) = 2 ^ a * (K * V) := by
    rw [show (2 : ℕ) - 1 = 1 from rfl]; ring
  have hpa : 2 ^ (j + 1) ∣ 2 ^ a * (K * V) :=
    Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
  have h := exact_merge_x (E := 1) (l := 2) (a := a) (c := j) (k := K) (t := 1) (V := V)
    (D' := 2 ^ j * C') (g := 1) (T' := sigma 1 (2 ^ (a + j))) Nat.prime_two hKpos
    (by norm_num) (by rwa [mul_one]) hV2 (by rwa [mul_one])
    (by rw [mul_one]; exact Nat.coprime_one_right K) (Nat.coprime_one_right V)
    (by
      rw [mul_one, hC]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hjb) C')
    (Dvd.dvd.mul_left hKC _)
    (one_mul _).symm
    (by
      rw [eterm]
      exact dvd_add (dvd_mul_right _ _)
        (Dvd.dvd.trans (pow_dvd_pow 2 (Nat.le_succ j)) hpa))
    (by
      rw [eterm]
      intro h1
      have h2 : 2 ^ (j + 1) ∣ 2 ^ j * C' := (Nat.dvd_add_left hpa).1 h1
      rw [pow_succ] at h2
      exact hC2 (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) j) h2))
    (by
      intro p hp hpK
      rw [mul_one] at hpK
      have hp1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
      by_cases hpT : p ∣ sigma 1 (2 ^ (a + j))
      · right; left
        refine ⟨hp1, ?_⟩
        obtain ⟨s, hs⟩ := hpT
        obtain ⟨r, hr⟩ := hKC
        rw [hs, hr]
        exact ⟨s * 2 ^ j * r, by ring⟩
      · by_cases hpsq : p ^ 2 ∣ C'
        · right; left
          refine ⟨hp1, ?_⟩
          obtain ⟨K1, hK1⟩ := hpK
          have hsq := hK
          rw [hK1] at hsq
          have hcop : Nat.Coprime p K1 := (Nat.squarefree_mul_iff.1 hsq).1
          have hK1C : K1 ∣ C' := Dvd.dvd.trans (Dvd.intro_left p hK1.symm) hKC
          have h3 : p ^ 2 * K1 ∣ C' :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left 2 hcop) hpsq hK1C
          have h4 : K * p ∣ C' := by
            rw [hK1, show p * K1 * p = p ^ 2 * K1 by ring]; exact h3
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_left h4 _) _
        · right; right
          rw [en]
          exact hnotX p (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpK, hK.ne_zero⟩, hpsq⟩) hpT)
    (by
      refine Nat.Coprime.mul_left ?_ (Nat.Coprime.mul_left ?_ hVC)
      · by_contra hnc
        obtain ⟨y, hy, hy1, hy2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
        exact hnotV y (Nat.mem_primeFactors.2 ⟨hy, hy2, hV.ne'⟩) hy1
      · exact Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hV2))
    (by rw [en]; exact hsz j hj0)
  rw [en] at h
  exact h

end A248008
