import OMAStatements.S_oeis_a088082

open OMA.S_oeis_a088082 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088082.main) := by
  intro h
  have g (n) (_ : 3 ≤ n) (_ : n ≤ 4) : Good (2 * n - 1) n := by
    intro r hr
    obtain ⟨_, _⟩ := Finset.mem_Icc.1 hr
    interval_cases n <;> interval_cases r <;> first | exact ⟨2, 3, by decide⟩ | exact ⟨3, 5, by decide⟩ | exact ⟨2, 5, by decide⟩ |
      exact ⟨3, 7, by decide⟩
  have hp := Nat.sInf_mem (s := {p | p.Prime ∧ Good p 4}) ⟨7, by decide, g 4 (by omega) le_rfl⟩
  obtain ⟨q, q', hq, -, _, _, hd⟩ := hp.2 4 (by decide)
  have := Nat.le_of_dvd (by omega) hd
  have := hq.two_le
  exact (by decide : ¬ Nat.Prime 4) (h 3 (by decide)
    ((Nat.sInf_le (s := {p | p.Prime ∧ Good p 3}) ⟨by decide, g 3 le_rfl (by omega)⟩).trans_lt
      (by show 5 < sInf {p | p.Prime ∧ Good p 4}; omega)))
