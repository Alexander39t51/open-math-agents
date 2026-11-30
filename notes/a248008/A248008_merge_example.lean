import Master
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
