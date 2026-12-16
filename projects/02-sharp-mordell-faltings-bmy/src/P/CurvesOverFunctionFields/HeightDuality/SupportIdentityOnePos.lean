import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

theorem supportIdentityOnePos : CenterInvariantDualCondition := by
  intro supportIdentity r
  obtain ⟨κ, hκ, h⟩ := supportIdentity r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C SubringUnivCondition l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.toIsOpenIsOpenConnConnData
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C SubringUnivCondition l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.integralIdentity A hA _ (co.lMembership hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.hAddMembership _ (co.succSuccNsmulMem h1 n) _ h5 using 1; module⟩

end Arithmetic.ModuliHeights.HeightDuality
