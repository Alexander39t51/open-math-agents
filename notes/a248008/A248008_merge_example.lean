import Master
import Mathlib.Data.ZMod.Basic
open ArithmeticFunction
namespace A248008

/-- Usage example: `n = 6 = 2 · 3` via `unified_merge` with `k = 2` saturated, `V = 3`,
`D₀ = σ(4) σ(3) = 28`, so `m = 22`. -/
example : ∃ m : ℕ, 0 < m ∧ m + 1 * (2 * 1) * 3 ∣ sigma 1 (m * (1 * (2 * 1) * 3)) := by
  have hs : sigma 1 (2 * (2 * 1)) * sigma 1 3 = 28 := by decide
  refine unified_merge (E := 1) (k := 2) (t := 1) (V := 3) (D0 := 28) ∅ 0 (by simp) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by simp)
    (by rw [hs]; norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
  intro p hp hpd
  right
  refine ⟨?_, Or.inr ?_⟩
  · intro h; exact hp.one_lt.ne' (Nat.dvd_one.1 h)
  · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by simpa using hpd)
    subst this; norm_num

end A248008

namespace A248008

lemma three_dvd_sigma_of_mod {w : ℕ} (hw : w % 3 = 2) : 3 ∣ sigma 1 w := by
  -- pairing d ↔ w/d in ZMod 3
  have hw3 : 3 ∣ w + 1 := by omega
  have hw0 : w ≠ 0 := by rintro rfl; omega
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply, Nat.cast_sum]
  have hwz : ((w : ℕ) : ZMod 3) + 1 = 0 := by
    have : ((w + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hw3
    simpa using this
  have h1 : ∀ x y : ZMod 3, x * y + 1 = 0 → x + y = 0 := by decide
  have h2 : ∀ x : ZMod 3, x * x + 1 ≠ 0 := by decide
  have key : ∀ d ∈ w.divisors, ((d : ℕ) : ZMod 3) * ((w / d : ℕ) : ZMod 3) + 1 = 0 := by
    intro d hd
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.1 hd).1]; exact hwz
  refine Finset.sum_involution (fun d _ => w / d) (fun d hd => h1 _ _ (key d hd)) ?_ ?_ ?_
  · intro d hd _ he
    have := key d hd
    rw [he] at this
    exact h2 _ this
  · intro d hd
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd).1, hw0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.1 hd).1 hw0

/-- `n = 26 = 2 · 13` via `unified_merge_boost`: `E = 2`, `V = 13`, `τ = 3`, `D₀ = 3 σ(13) = 42`,
so `m = 16`; the cofactor `E w = 32 ≡ 2 (mod 3)`. -/
example : ∃ m : ℕ, 0 < m ∧ m + 2 * (1 * 1) * 13 ∣ sigma 1 (m * (2 * (1 * 1) * 13)) := by
  have hs : sigma 1 (1 * (1 * 1)) * sigma 1 13 = 14 := by decide
  refine unified_merge_boost (E := 2) (k := 1) (t := 1) (V := 13) (D0 := 42) (L := 1) (τ := 3)
    ∅ {1} (by simp) (by norm_num) (by simp) (by simp) (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
    (by rw [hs]) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · intro h hh w hw
    have h1 : h = 1 := by simpa using hh
    subst h1
    have hw16 : w = 16 := by omega
    subst hw16
    exact three_dvd_sigma_of_mod (by norm_num)
  · intro p hp hpd
    exact absurd (Nat.dvd_one.1 (by simpa using hpd)) hp.one_lt.ne'

/-- `n = 10 = 2 · 5` via `exact_merge` at `ℓ = 2`: `D' = σ(5) = 6`, `D' + n = 16 = 2⁴`, so `c = 4`,
`D = σ(2⁵) · 6 = 378` and `m = 368 = 2⁴ · 23`. -/
example : ∃ m : ℕ, 0 < m ∧ m + 1 * 2 ^ 1 * (1 * 1) * 5 ∣ sigma 1 (m * (1 * 2 ^ 1 * (1 * 1) * 5)) := by
  have hs : sigma 1 (1 * (1 * 1)) * sigma 1 5 = 6 := by decide
  have hT : sigma 1 (2 ^ (1 + 4)) = 63 := by decide
  refine exact_merge (E := 1) (l := 2) (a := 1) (c := 4) (k := 1) (t := 1) (V := 5) (D' := 6)
    Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hs]) (by norm_num) (by norm_num) (by norm_num) ?_
    (by rw [hT]; norm_num) (by rw [hT]; norm_num)
  intro p hp hpd
  exact absurd (Nat.dvd_one.1 (by simpa using hpd)) hp.one_lt.ne'

end A248008
