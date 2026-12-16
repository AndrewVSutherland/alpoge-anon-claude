import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

theorem dimRange : BoundedDegreeCondition_6 := by
  intro key G _ C SubringUnivCondition r l X w P hP N hN H hH ε hε hs
  have co := w.toIsOpenIsOpenConnConnData
  obtain ⟨τ, hτ, h⟩ := key r
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * τ / ε)
  have hu0 : 0 < u := by exact_mod_cast (show 0 < 2 * τ / ε by positivity).trans_le hu
  rw [div_le_iff₀ hε] at hu
  obtain ⟨c, hc⟩ := w.dom H hH N hN
  obtain ⟨d, hd⟩ := w.dom H hH X w.mem
  have logInProof_5 := co.succSuccNsmulMem (co.sub hH)
  have hl : ∀ A ∈ C, ∀ B ∈ C, ∀ b : ℕ, 0 < b → l A (b • B) = b * l A B := fun A hA B hB b hb => by
    simpa using w.hom A hA B hB 1 b one_pos hb
  have step : ∀ j : ℕ, (∃ n : ℕ, (n + 1) • (u • (P - N) + j • H - H) ∈ SubringUnivCondition) → ∃ n : ℕ, n • (P - N) - H ∈ SubringUnivCondition := by
    intro j
    induction j with
    | zero => exact fun ⟨n, hn⟩ => ⟨(n + 1) * u, by convert co.hAddMembership _ hn _ (logInProof_5 n) using 1; module⟩
    | succ j ih =>
      rintro ⟨n, hn⟩
      have m1 := co.lMembership hP hu0
      have prodEqMul := co.lMembership hH j.succ_pos
      obtain ⟨m, hm, h1⟩ := h G C SubringUnivCondition l X w _ (co.coeffIdentity _ m1 _ prodEqMul) _ (co.lMembership hN hu0) _ (co.lMembership hH two_pos)
        ((n + 1) * (d + 1)) (by positivity) (by
          convert co.hAddMembership _ (co.hAddMembership _ (co.succSuccNsmulMem hn (d + 1)) _ hd) _ (logInProof_5 (n * (d + 1) + 1)) using 1
          rw [Nat.succ_eq_add_one]; module) fun A hA => by
          rw [w.add A hA _ m1 _ prodEqMul, hl A hA P hP u hu0, hl A hA N hN u hu0, hl A hA H hH 2 two_pos]
          have := mul_le_mul_of_nonneg_left (hs A hA) u.cast_nonneg
          have := mul_le_mul_of_nonneg_right hu (w.pos A hA H hH).le
          have := w.pos A hA _ prodEqMul
          push_cast
          linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact ih ⟨m, by convert h1 using 2; rw [Nat.succ_eq_add_one]; module⟩
  exact step (u * c + 1) ⟨0, by convert co.succSuccNsmulMem (co.hAddMembership _ hc _ (co.sub hP)) u using 1; module⟩

end Arithmetic.ModuliHeights.HeightDuality
