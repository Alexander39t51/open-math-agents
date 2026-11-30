import ThreeP

/-!
# A248008: tools for `n = p q r` (three distinct odd primes)

Certificates here are of the form `m = D - n` with `D ∣ σ(K²) σ(V)`, `n = E · K · V`
(`merge_KE_core`).  A certificate fails only if some prime `x ∣ K` has `x² ∣ D - n`.  The lemmas
below run a pigeonhole **across different certificate types**: two certificates `D`, `D'` cannot
both be killed by `x` unless `x² ∣ D' - D`.

* `kvv`      : `K = {x}`, `V = {y, z}`, options `D`, `D/2`.
* `ekv_vkv`  : `K = {x}`; a prime `e ∥ σ(x²)(z+1)` is either put in the free cofactor `E`
               or kept in `V` with `e` divided out; the two values of `D` differ by `D/e`.
* `ekv_kkv`  : `K = {x}`, `E = {e}` against `K = {e, x}` when `e² ∣ σ(x²)(z+1)`.
* `kkv3`     : `K = {x, y}`, `V = {z}`, three options `D/1, D/2, D/3`.
* `kkv2sat`  : `K = {x, y}` with `x` saturated, two options.
-/

open ArithmeticFunction

namespace A248008
namespace PQR

lemma sigma_p {x : ℕ} (hx : x.Prime) : sigma 1 x = x + 1 := by
  rw [sigma_one_apply, hx.sum_divisors]

lemma sigma_two {y z : ℕ} (hy : y.Prime) (hz : z.Prime) (h : y ≠ z) :
    sigma 1 (y * z) = (y + 1) * (z + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hy hz).2 h), sigma_p hy,
    sigma_p hz]

lemma sigma_sq_two {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) :
    sigma 1 ((x * y) ^ 2) = (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (Nat.Coprime.pow 2 2 ((Nat.coprime_primes hx hy).2 h)), sigma_prime_sq' hx, sigma_prime_sq' hy]

lemma cop {x A : ℕ} (hx : x.Prime) (h : ¬ x ∣ A) : Nat.Coprime x A :=
  (hx.coprime_iff_not_dvd).2 h

lemma ndvd_mul {x A B : ℕ} (hx : x.Prime) (hA : ¬ x ∣ A) (hB : ¬ x ∣ B) : ¬ x ∣ A * B :=
  fun h => ((hx.dvd_mul).1 h).elim hA hB

lemma ndvd_prime {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) : ¬ x ∣ y :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hx hy).1 hd)

lemma mul_lt' {a b c d : ℕ} (h1 : a ≤ c) (h2 : b < d) (hc : 0 < c) : a * b < c * d :=
  lt_of_le_of_lt (Nat.mul_le_mul_right b h1) (Nat.mul_lt_mul_of_pos_left h2 hc)

lemma sat {x D n : ℕ} (hD : x ^ 2 ∣ D) (hn : ¬ x ^ 2 ∣ n) (hlt : n ≤ D) : ¬ x ^ 2 ∣ D - n := by
  intro h
  have e : n = D - (D - n) := by omega
  rw [e] at hn
  exact hn (Nat.dvd_sub hD h)

lemma excl {X D D' n T : ℕ} (hT : D' = D + T) (hlt : n ≤ D) (h1 : X ∣ D - n)
    (h2 : X ∣ D' - n) : X ∣ T := by
  have e : T = (D' - n) - (D - n) := by omega
  rw [e]
  exact Nat.dvd_sub h2 h1

lemma sq_dvd_of_mul {x c G : ℕ} (hx : x.Prime) (hc : ¬ x ∣ c) (h : x ^ 2 ∣ c * G) : x ^ 2 ∣ G :=
  (Nat.Coprime.pow_left 2 (cop hx hc)).dvd_of_dvd_mul_left h

lemma not_sq {x M : ℕ} (hx : x.Prime) (h : ¬ x ∣ M) : ¬ x ^ 2 ∣ x * M := by
  intro hd
  rw [pow_two] at hd
  exact h (Nat.dvd_of_mul_dvd_mul_left hx.pos hd)

lemma pig {x G n a b : ℕ} (hx : x.Prime) (hab : a ≤ b) (hxc : ¬ x ∣ b - a) (hGs : ¬ x ^ 2 ∣ G)
    (hlt : n ≤ a * G) (h1 : x ^ 2 ∣ a * G - n) (h2 : x ^ 2 ∣ b * G - n) : False := by
  have hT : b * G = a * G + (b - a) * G := by
    rw [← Nat.add_mul]; congr 1; omega
  exact hGs (sq_dvd_of_mul hx hxc (excl hT hlt h1 h2))

/-- Certificate with one merged prime. -/
theorem cand1 {E x V D : ℕ} (hx : x.Prime) (hxV : Nat.Coprime x V) (hxE : Nat.Coprime x E)
    (hVE : Nat.Coprime V E) (hlt : E * x * V < D) (hDd : D ∣ (x ^ 2 + x + 1) * sigma 1 V)
    (hxD : x ∣ D) (hDV : Nat.Coprime D V) (hk : ¬ x ^ 2 ∣ D - E * x * V) :
    ∃ m : ℕ, 0 < m ∧ m + E * x * V ∣ sigma 1 (m * (E * x * V)) := by
  refine merge_KE_core hxV hxE hVE hlt (by rw [sigma_prime_sq' hx]; exact hDd) hxD ?_ hDV
  intro w hw
  refine (cop hx ?_).symm
  intro h
  apply hk
  rw [hw, pow_two]
  exact Nat.mul_dvd_mul_left x h

/-- Certificate with two merged primes. -/
theorem cand2 {E x y V D : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y)
    (hKV : Nat.Coprime (x * y) V) (hKE : Nat.Coprime (x * y) E) (hVE : Nat.Coprime V E)
    (hlt : E * (x * y) * V < D)
    (hDd : D ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) * sigma 1 V) (hxD : x * y ∣ D)
    (hDV : Nat.Coprime D V) (hkx : ¬ x ^ 2 ∣ D - E * (x * y) * V)
    (hky : ¬ y ^ 2 ∣ D - E * (x * y) * V) :
    ∃ m : ℕ, 0 < m ∧ m + E * (x * y) * V ∣ sigma 1 (m * (E * (x * y) * V)) := by
  refine merge_KE_core hKV hKE hVE hlt (by rw [sigma_sq_two hx hy hxy]; exact hDd) hxD ?_ hDV
  intro w hw
  refine Nat.Coprime.mul_right ?_ ?_
  · refine (cop hx ?_).symm
    intro h
    apply hkx
    rw [hw, pow_two]
    obtain ⟨v, rfl⟩ := h
    exact ⟨y * v, by ring⟩
  · refine (cop hy ?_).symm
    intro h
    apply hky
    rw [hw, pow_two]
    obtain ⟨v, rfl⟩ := h
    exact ⟨x * v, by ring⟩

/-- `K = {x}`, `V = {y, z}`: options `G` and `2G`, `2G = σ(x²)(y+1)(z+1)`. -/
theorem kvv {x y z u : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hy2 : y ≠ 2) (hz2 : z ≠ 2) (hu : y + 1 = 2 * u)
    (hxd : x ∣ u * (z + 1))
    (hcy : ¬ y ∣ (x ^ 2 + x + 1) * (u * (z + 1)))
    (hcz : ¬ z ∣ (x ^ 2 + x + 1) * (u * (z + 1))) :
    ∃ m : ℕ, 0 < m ∧ m + x * (y * z) ∣ sigma 1 (m * (x * (y * z))) := by
  obtain ⟨G, hG⟩ : ∃ G, G = (x ^ 2 + x + 1) * (u * (z + 1)) := ⟨_, rfl⟩
  rw [← hG] at hcy hcz
  have e1 : 1 * x * (y * z) = x * (y * z) := by ring
  have hsV : sigma 1 (y * z) = (y + 1) * (z + 1) := sigma_two hy hz hyz
  have cxV : Nat.Coprime x (y * z) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hx hy).2 hxy) ((Nat.coprime_primes hx hz).2 hxz)
  have h2G : (x ^ 2 + x + 1) * sigma 1 (y * z) = 2 * G := by rw [hsV, hu, hG]; ring
  have hxG : x ∣ G := by rw [hG]; exact hxd.mul_left _
  have cGV : Nat.Coprime G (y * z) := Nat.Coprime.mul_right (cop hy hcy).symm (cop hz hcz).symm
  have c2V : Nat.Coprime 2 (y * z) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two hy).2 (Ne.symm hy2))
      ((Nat.coprime_primes Nat.prime_two hz).2 (Ne.symm hz2))
  have hlt : 1 * x * (y * z) < G := by
    have h1 : y * z < 2 * (u * (z + 1)) := by rw [← mul_assoc, ← hu]; nlinarith
    have h2 : 2 * x ≤ x ^ 2 + x + 1 := by nlinarith
    have h3 : (2 * x) * (y * z) < (x ^ 2 + x + 1) * (2 * (u * (z + 1))) :=
      mul_lt' h2 h1 (by positivity)
    have e2 : (2 * x) * (y * z) = 2 * (1 * x * (y * z)) := by ring
    have e3 : (x ^ 2 + x + 1) * (2 * (u * (z + 1))) = 2 * G := by rw [hG]; ring
    rw [e2, e3] at h3
    exact Nat.lt_of_mul_lt_mul_left h3
  have hn : ¬ x ^ 2 ∣ 1 * x * (y * z) := by
    rw [e1]; exact not_sq hx ((hx.coprime_iff_not_dvd).1 cxV)
  have fin : ∀ D, D ∣ 2 * G → x ∣ D → Nat.Coprime D (y * z) → 1 * x * (y * z) < D →
      ¬ x ^ 2 ∣ D - 1 * x * (y * z) →
      ∃ m : ℕ, 0 < m ∧ m + x * (y * z) ∣ sigma 1 (m * (x * (y * z))) := by
    intro D hD hxD hDV hl hk
    have := cand1 (E := 1) hx cxV (Nat.coprime_one_right _) (Nat.coprime_one_right _) hl
      (by rw [h2G]; exact hD) hxD hDV hk
    rwa [e1] at this
  by_cases hs : x ^ 2 ∣ G
  · exact fin G (dvd_mul_left _ _) hxG cGV hlt (sat hs hn hlt.le)
  · by_cases hk : x ^ 2 ∣ G - 1 * x * (y * z)
    · refine fin (2 * G) dvd_rfl (hxG.mul_left 2) (Nat.Coprime.mul_left c2V cGV)
        (lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left G (by norm_num))) ?_
      intro h2
      exact hs (excl (T := G) (by ring) hlt.le hk h2)
    · exact fin G (dvd_mul_left _ _) hxG cGV hlt hk

/-- `K = {x}`, a smaller prime `e ∥ σ(x²)(z+1)`: either `E = {e}` (`D = eT`) or `e ∈ V` with
`e` divided out (`D = (e+1) T`).  The two differ by `T`, so `x` cannot kill both. -/
theorem ekv_vkv {e x z T : ℕ} (he : e.Prime) (hx : x.Prime) (hz : z.Prime) (hex : e < x)
    (hez : e ≠ z) (hxz : x ≠ z) (hS : (x ^ 2 + x + 1) * (z + 1) = e * T) (heT : ¬ e ∣ T)
    (hxd : x ∣ z + 1) (hzx : ¬ z ∣ x ^ 2 + x + 1) (hze : ¬ z ∣ e + 1) :
    ∃ m : ℕ, 0 < m ∧ m + e * x * z ∣ sigma 1 (m * (e * x * z)) := by
  have hxe : x ≠ e := by omega
  have cxe : Nat.Coprime x e := (Nat.coprime_primes hx he).2 hxe
  have cxz : Nat.Coprime x z := (Nat.coprime_primes hx hz).2 hxz
  have cze : Nat.Coprime z e := (Nat.coprime_primes hz he).2 (Ne.symm hez)
  have hzS : ¬ z ∣ e * T := by
    rw [← hS]; exact ndvd_mul hz hzx (not_dvd_succ_self hz.two_le)
  have hzT : ¬ z ∣ T := fun h => hzS (h.mul_left e)
  have hxS : x ∣ e * T := by rw [← hS]; exact hxd.mul_left _
  have hxT : x ∣ T := cxe.dvd_of_dvd_mul_left hxS
  have hltZ : e * x * z < e * T := by
    rw [← hS]
    have h1 : e * x ≤ x ^ 2 + x + 1 := by nlinarith
    exact mul_lt' h1 (Nat.lt_succ_self z) (by positivity)
  have hn : ¬ x ^ 2 ∣ e * x * z := by
    rw [show e * x * z = x * (e * z) by ring]
    exact not_sq hx (ndvd_mul hx (ndvd_prime hx he hxe) (ndvd_prime hx hz hxz))
  have e' : 1 * x * (e * z) = e * x * z := by ring
  have Zc : ¬ x ^ 2 ∣ e * T - e * x * z →
      ∃ m : ℕ, 0 < m ∧ m + e * x * z ∣ sigma 1 (m * (e * x * z)) := fun hk =>
    cand1 (E := e) hx cxz cxe cze hltZ (by rw [sigma_p hz]; exact dvd_of_eq hS.symm) hxS
      (cop hz hzS).symm hk
  by_cases hs : x ^ 2 ∣ T
  · exact Zc (sat (hs.mul_left e) hn hltZ.le)
  · by_cases hk : x ^ 2 ∣ e * T - e * x * z
    · have hltW : 1 * x * (e * z) < T * (e + 1) := by
        rw [e']
        exact lt_of_lt_of_le hltZ (by rw [mul_comm e T]; exact Nat.mul_le_mul_left T (Nat.le_succ e))
      have hkW : ¬ x ^ 2 ∣ T * (e + 1) - 1 * x * (e * z) := by
        intro h2
        rw [e'] at h2
        exact hs (excl (T := T) (by ring) hltZ.le hk h2)
      have := cand1 (E := 1) (V := e * z) (D := T * (e + 1)) hx (Nat.Coprime.mul_right cxe cxz)
        (Nat.coprime_one_right _) (Nat.coprime_one_right _) hltW
        (by
          rw [sigma_two he hz hez]
          refine ⟨e, ?_⟩
          rw [show (x ^ 2 + x + 1) * ((e + 1) * (z + 1)) = (e + 1) * ((x ^ 2 + x + 1) * (z + 1))
            by ring, hS]
          ring)
        (hxT.mul_right _)
        (Nat.Coprime.mul_right
          (cop he (ndvd_mul he heT (not_dvd_succ_self he.two_le))).symm
          (cop hz (ndvd_mul hz hzT hze)).symm) hkW
      rwa [e'] at this
    · exact Zc hk

/-- `K = {x}`, `E = {e}` against `K = {e, x}` when `e² ∣ σ(x²)(z+1)`. -/
theorem ekv_kkv {e x z : ℕ} (he : e.Prime) (hx : x.Prime) (hz : z.Prime) (hex : e < x)
    (hez : e ≠ z) (hxz : x ≠ z) (he2 : e ^ 2 ∣ (x ^ 2 + x + 1) * (z + 1)) (hxd : x ∣ z + 1)
    (hzx : ¬ z ∣ x ^ 2 + x + 1) (hze : ¬ z ∣ e ^ 2 + e + 1) (hxe1 : ¬ x ∣ e + 1) :
    ∃ m : ℕ, 0 < m ∧ m + e * x * z ∣ sigma 1 (m * (e * x * z)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = (x ^ 2 + x + 1) * (z + 1) := ⟨_, rfl⟩
  rw [← hS] at he2
  have hxe : x ≠ e := by omega
  have cxe : Nat.Coprime x e := (Nat.coprime_primes hx he).2 hxe
  have cxz : Nat.Coprime x z := (Nat.coprime_primes hx hz).2 hxz
  have cze : Nat.Coprime z e := (Nat.coprime_primes hz he).2 (Ne.symm hez)
  have hzS : ¬ z ∣ S := by
    rw [hS]; exact ndvd_mul hz hzx (not_dvd_succ_self hz.two_le)
  have hxS : x ∣ S := by rw [hS]; exact hxd.mul_left _
  have heS : e ∣ S := (dvd_pow_self e two_ne_zero).trans he2
  have hltZ : e * x * z < S := by
    rw [hS]
    have h1 : e * x ≤ x ^ 2 + x + 1 := by nlinarith
    exact mul_lt' h1 (Nat.lt_succ_self z) (by positivity)
  have hn : ¬ x ^ 2 ∣ e * x * z := by
    rw [show e * x * z = x * (e * z) by ring]
    exact not_sq hx (ndvd_mul hx (ndvd_prime hx he hxe) (ndvd_prime hx hz hxz))
  have hne : ¬ e ^ 2 ∣ e * x * z := by
    rw [show e * x * z = e * (x * z) by ring]
    exact not_sq he (ndvd_mul he (ndvd_prime he hx (Ne.symm hxe)) (ndvd_prime he hz hez))
  have e' : 1 * (e * x) * z = e * x * z := by ring
  have Zc : ¬ x ^ 2 ∣ S - e * x * z →
      ∃ m : ℕ, 0 < m ∧ m + e * x * z ∣ sigma 1 (m * (e * x * z)) := fun hk =>
    cand1 (E := e) hx cxz cxe cze hltZ (dvd_of_eq (by rw [sigma_p hz, hS])) hxS
      (cop hz hzS).symm hk
  by_cases hs : x ^ 2 ∣ S
  · exact Zc (sat hs hn hltZ.le)
  · by_cases hk : x ^ 2 ∣ S - e * x * z
    · have hltY : 1 * (e * x) * z < (e ^ 2 + e + 1) * S := by
        rw [e']
        exact lt_of_lt_of_le hltZ (Nat.le_mul_of_pos_left S (by positivity))
      have hkx : ¬ x ^ 2 ∣ (e ^ 2 + e + 1) * S - 1 * (e * x) * z := by
        intro h2
        rw [e'] at h2
        have h3 := excl (T := (e ^ 2 + e) * S) (by ring) hltZ.le hk h2
        refine hs (sq_dvd_of_mul hx ?_ h3)
        rw [show e ^ 2 + e = e * (e + 1) by ring]
        exact ndvd_mul hx (ndvd_prime hx he hxe) hxe1
      have hke : ¬ e ^ 2 ∣ (e ^ 2 + e + 1) * S - 1 * (e * x) * z := by
        rw [e']
        exact sat (he2.mul_left _) hne
          (le_trans hltZ.le (Nat.le_mul_of_pos_left S (by positivity)))
      have := cand2 (E := 1) (V := z) (D := (e ^ 2 + e + 1) * S) he hx (Ne.symm hxe)
        (Nat.Coprime.mul_left cze.symm cxz) (Nat.coprime_one_right _) (Nat.coprime_one_right _)
        hltY (dvd_of_eq (by rw [sigma_p hz, hS]; ring))
        ((Nat.Coprime.mul_dvd_of_dvd_of_dvd cxe.symm heS hxS).mul_left _)
        (cop hz (ndvd_mul hz hze hzS)).symm hke hkx
      rwa [e'] at this
    · exact Zc hk

lemma three_kill {x G n : ℕ} (hx : x.Prime) (hx5 : 5 ≤ x) (hn : ¬ x ^ 2 ∣ n) (hlt : n ≤ 2 * G) :
    ¬ (x ^ 2 ∣ 2 * G - n ∧ x ^ 2 ∣ 3 * G - n) ∧ ¬ (x ^ 2 ∣ 2 * G - n ∧ x ^ 2 ∣ 6 * G - n) ∧
    ¬ (x ^ 2 ∣ 3 * G - n ∧ x ^ 2 ∣ 6 * G - n) := by
  have nd : ∀ c : ℕ, 0 < c → c < 5 → ¬ x ∣ c := fun c h0 h5 h => by
    have := Nat.le_of_dvd h0 h; omega
  by_cases hs : x ^ 2 ∣ G
  · have s2 := sat (hs.mul_left 2) hn hlt
    have s3 := sat (hs.mul_left 3) hn (by omega)
    exact ⟨fun h => s2 h.1, fun h => s2 h.1, fun h => s3 h.1⟩
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact pig (a := 2) (b := 3) hx (by norm_num) (nd _ (by norm_num) (by norm_num)) hs hlt
        h.1 h.2
    · exact pig (a := 2) (b := 6) hx (by norm_num) (nd _ (by norm_num) (by norm_num)) hs hlt
        h.1 h.2
    · exact pig (a := 3) (b := 6) hx (by norm_num) (nd _ (by norm_num) (by norm_num)) hs
        (by omega) h.1 h.2

/-- `K = {x, y}`, `V = {z}`, options `2G`, `3G`, `6G` with `6G ∣ σ(x²)σ(y²)(z+1)`. -/
theorem kkv3 {x y z G : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hx5 : 5 ≤ x)
    (hy5 : 5 ≤ y) (hz5 : 5 ≤ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hG : 6 * G ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) * (z + 1)) (hxG : x ∣ G) (hyG : y ∣ G)
    (hzG : ¬ z ∣ G) (hlt : x * y * z < 2 * G) :
    ∃ m : ℕ, 0 < m ∧ m + x * y * z ∣ sigma 1 (m * (x * y * z)) := by
  have e1 : 1 * (x * y) * z = x * y * z := by ring
  have cxy : Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hxy
  have cKV : Nat.Coprime (x * y) z :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hx hz).2 hxz) ((Nat.coprime_primes hy hz).2 hyz)
  have hKG : x * y ∣ G := Nat.Coprime.mul_dvd_of_dvd_of_dvd cxy hxG hyG
  have hnx : ¬ x ^ 2 ∣ x * y * z := by
    rw [show x * y * z = x * (y * z) by ring]
    exact not_sq hx (ndvd_mul hx (ndvd_prime hx hy hxy) (ndvd_prime hx hz hxz))
  have hny : ¬ y ^ 2 ∣ x * y * z := by
    rw [show x * y * z = y * (x * z) by ring]
    exact not_sq hy (ndvd_mul hy (ndvd_prime hy hx (Ne.symm hxy)) (ndvd_prime hy hz hyz))
  have h6 : ¬ z ∣ 6 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num) h
    interval_cases z
    · omega
    · exact absurd hz (by norm_num)
  have fin : ∀ c : ℕ, c ∣ 6 → 2 ≤ c → ¬ x ^ 2 ∣ c * G - x * y * z →
      ¬ y ^ 2 ∣ c * G - x * y * z →
      ∃ m : ℕ, 0 < m ∧ m + x * y * z ∣ sigma 1 (m * (x * y * z)) := by
    intro c hc hc2 hkx hky
    have := cand2 (E := 1) (V := z) (D := c * G) hx hy hxy cKV (Nat.coprime_one_right _)
      (Nat.coprime_one_right _)
      (by rw [e1]; exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right G hc2))
      (by rw [sigma_p hz]; exact (Nat.mul_dvd_mul_right hc G).trans hG)
      (hKG.mul_left c)
      (cop hz (ndvd_mul hz (fun h => h6 (h.trans hc)) hzG)).symm
      (by rw [e1]; exact hkx) (by rw [e1]; exact hky)
    rwa [e1] at this
  obtain ⟨a1, a2, a3⟩ := three_kill hx hx5 hnx hlt.le
  obtain ⟨b1, b2, b3⟩ := three_kill hy hy5 hny hlt.le
  have key : (¬ x ^ 2 ∣ 2 * G - x * y * z ∧ ¬ y ^ 2 ∣ 2 * G - x * y * z) ∨
      (¬ x ^ 2 ∣ 3 * G - x * y * z ∧ ¬ y ^ 2 ∣ 3 * G - x * y * z) ∨
      (¬ x ^ 2 ∣ 6 * G - x * y * z ∧ ¬ y ^ 2 ∣ 6 * G - x * y * z) := by tauto
  rcases key with h | h | h
  · exact fin 2 (by norm_num) le_rfl h.1 h.2
  · exact fin 3 (by norm_num) (by norm_num) h.1 h.2
  · exact fin 6 dvd_rfl (by norm_num) h.1 h.2

/-- `K = {x, y}` with `x` saturated (`x² ∣ G`), `V = {z}`, options `G`, `2G`. -/
theorem kkv2sat {x y z G : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hz2 : z ≠ 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hG : 2 * G ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) * (z + 1)) (hxG : x ^ 2 ∣ G) (hyG : y ∣ G)
    (hzG : ¬ z ∣ G) (hlt : x * y * z < G) :
    ∃ m : ℕ, 0 < m ∧ m + x * y * z ∣ sigma 1 (m * (x * y * z)) := by
  have e1 : 1 * (x * y) * z = x * y * z := by ring
  have cxy : Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hxy
  have cKV : Nat.Coprime (x * y) z :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hx hz).2 hxz) ((Nat.coprime_primes hy hz).2 hyz)
  have hxG' : x ∣ G := (dvd_pow_self x two_ne_zero).trans hxG
  have hKG : x * y ∣ G := Nat.Coprime.mul_dvd_of_dvd_of_dvd cxy hxG' hyG
  have hnx : ¬ x ^ 2 ∣ x * y * z := by
    rw [show x * y * z = x * (y * z) by ring]
    exact not_sq hx (ndvd_mul hx (ndvd_prime hx hy hxy) (ndvd_prime hx hz hxz))
  have hny : ¬ y ^ 2 ∣ x * y * z := by
    rw [show x * y * z = y * (x * z) by ring]
    exact not_sq hy (ndvd_mul hy (ndvd_prime hy hx (Ne.symm hxy)) (ndvd_prime hy hz hyz))
  have hz2' : ¬ z ∣ 2 := ndvd_prime hz Nat.prime_two hz2
  have fin : ∀ c : ℕ, c ∣ 2 → 1 ≤ c → ¬ y ^ 2 ∣ c * G - x * y * z →
      ∃ m : ℕ, 0 < m ∧ m + x * y * z ∣ sigma 1 (m * (x * y * z)) := by
    intro c hc hc1 hky
    have hl : x * y * z < c * G := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left G hc1)
    have := cand2 (E := 1) (V := z) (D := c * G) hx hy hxy cKV (Nat.coprime_one_right _)
      (Nat.coprime_one_right _) (by rw [e1]; exact hl)
      (by rw [sigma_p hz]; exact (Nat.mul_dvd_mul_right hc G).trans hG)
      (hKG.mul_left c)
      (cop hz (ndvd_mul hz (fun h => hz2' (h.trans hc)) hzG)).symm
      (by rw [e1]; exact sat (hxG.mul_left c) hnx hl.le) (by rw [e1]; exact hky)
    rwa [e1] at this
  have hlt1 : x * y * z ≤ 1 * G := by rw [one_mul]; exact hlt.le
  by_cases hs : y ^ 2 ∣ G
  · exact fin 1 (one_dvd _) le_rfl (sat (hs.mul_left 1) hny hlt1)
  · by_cases hk : y ^ 2 ∣ 1 * G - x * y * z
    · refine fin 2 dvd_rfl (by norm_num) ?_
      intro h2
      refine pig (a := 1) (b := 2) hy (by norm_num) ?_ hs hlt1 hk h2
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      have := hy.two_le
      omega
    · exact fin 1 (one_dvd _) le_rfl hk

/-- `x ∣ y + 1` and `y ∣ x² + x + 1` cannot both hold (odd prime `x < y`). -/
lemma L1 {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hx3 : 3 ≤ x) (hxy : x < y) (h : x ∣ y + 1) :
    ¬ y ∣ x ^ 2 + x + 1 := by
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ := h
  have hk2 : 2 ≤ k := by
    by_contra hk'
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at hj
    · exact h0
  have h1 : x * k * j = x ^ 2 + x + 1 + j := by
    have e : (y + 1) * j = y * j + j := by ring
    rw [hk] at e
    rw [e, ← hj]
  have h2 : x ∣ j + 1 := by
    have h3 : x ∣ x ^ 2 + x + 1 + j := ⟨k * j, by rw [← h1]; ring⟩
    have h4 : x ^ 2 + x + 1 + j = x * (x + 1) + (j + 1) := by ring
    rw [h4] at h3
    exact (Nat.dvd_add_right (dvd_mul_right x (x + 1))).1 h3
  have hjx : x ≤ j + 1 := Nat.le_of_dvd (by omega) h2
  have hy2 : 2 * x ≤ y + 1 := by
    rw [hk]; nlinarith
  rcases Nat.lt_or_ge x 5 with h5 | h5
  · have hx3' : x = 3 := by
      interval_cases x
      · rfl
      · exact absurd hx (by norm_num)
    subst hx3'
    have hy13 : y ∣ 13 := ⟨j, by omega⟩
    have h13 : y = 13 := (Nat.prime_dvd_prime_iff_eq hy (by norm_num)).1 hy13
    subst h13
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, x = d + 5 := ⟨x - 5, by omega⟩
    have hyl : 2 * d + 9 ≤ y := by omega
    have hjl : d + 4 ≤ j := by omega
    have := Nat.mul_le_mul hyl hjl
    nlinarith

/-- `x ∣ y + 1` implies `x ∤ y² + y + 1`. -/
lemma L2 {x y : ℕ} (hx2 : 2 ≤ x) (h : x ∣ y + 1) : ¬ x ∣ y ^ 2 + y + 1 := by
  intro h2
  have e : y ^ 2 + y + 1 = y * (y + 1) + 1 := by ring
  rw [e] at h2
  have h3 := (Nat.dvd_add_right (h.mul_left y)).1 h2
  have := Nat.le_of_dvd one_pos h3
  omega

/-- A larger odd prime never divides `x + 1`. -/
lemma F1 {x y : ℕ} (hxo : x % 2 = 1) (hyo : y % 2 = 1) (hxy : x < y) : ¬ y ∣ x + 1 := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- A prime `r ≠ 3` dividing some `x² + x + 1` is `≡ 1 (mod 3)`, so `3 ∣ r² + r + 1`. -/
lemma three_dvd_s2 {r x : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) (h : r ∣ x ^ 2 + x + 1) :
    ∃ t, r ^ 2 + r + 1 = 3 * t := by
  have h2 : r % 3 ≠ 2 := fun h2 => not_dvd_cyclo_three hr h2 h
  have h0 : r % 3 ≠ 0 := fun h0 =>
    hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 1 := ⟨r / 3, by omega⟩
  exact ⟨3 * k ^ 2 + 3 * k + 1, by ring⟩

end PQR
end A248008
