module
public import P.EffectiveHeightBounds.WittMinpolySplitting.NumberFieldAlgebraMapCondition
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma weightIdentity (g : ℕ) (hg : 2 ≤ g) :
    ((g * arithmeticAbelianHeights_2 g - 2 : ℕ) : ℝ) = (g : ℝ) * arithmeticAbelianHeights_2 g - 2 := by
  have h2 : 2 ≤ g * arithmeticAbelianHeights_2 g := by
    have : 1 ≤ arithmeticAbelianHeights_2 g := by unfold arithmeticAbelianHeights_2; omega
    nlinarith
  push_cast [h2]
  ring

theorem arithmeticAbelianHeights_234 (hθ : ConeCondition_3) (hS : ConeCondition_10)
    (hA : ConeMatrixCondition_2) (hR : NumberFieldAlgebraMapCondition_4) : ArithmeticAbelianHeightsCondition_202 := by
  intro g hg
  obtain ⟨M₀, hOneBound_23, hMBound_12⟩ := hθ g hg
  refine ⟨M₀, hOneBound_23, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, intermediateFieldInProof_131, midInProof_2⟩ := hMBound_12 M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M intermediateFieldInProof_131
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.NumberFieldFinrankCondition_18 g (g * arithmeticAbelianHeights_2 g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * arithmeticAbelianHeights_2 g - 2) b hg0 midInProof_2 (D * d) ε hε
  choose C sizesInProof_6 using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨hValue_3, hValue_2, value, c, hc, hvalImpl⟩ := intermediateFieldInProof_131.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, hWfImpl⟩ := hvalImpl τ hτ
  have reflInProof_10 : ∃ f, genFinsuppMembership M τ f ≠ 0 := by
    refine ⟨hValue_2 f₀, fun h => hf₀ ?_⟩
    rw [hWfImpl f₀, h, mul_zero]
  have hy' : ArithmeticAbelianHeightsCondition (i.comp (algebraMap L L')) (expInProof M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', hConeEquiv, hConeEquivFrame, y'', κ, hi'', hdegImpl, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ reflInProof_10 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨hLInProof_9, hMulLeMulOfNonnegLeftIdentity_10⟩ := hw
  have hLInProof_3 : hLInProof_9 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := reflInProof_10
    exact hf (by rw [hMulLeMulOfNonnegLeftIdentity_10]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.elimAlgebraMap (y ∘ hConeEquiv) y'') (𝒞.W f) with hw₁
  have hLInProof_4 : logHeightFinrank_3 L w₁ = logHeightFinrank_3 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i hConeEquivFrame w₁ w (κ * hLInProof_9) hi'' (mul_ne_zero hκ hLInProof_3) ?_
    intro f
    rw [hw₁, hW f, hMulLeMulOfNonnegLeftIdentity_10]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have hDPos : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have htower : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have coeffInProof_54 : finrank ℚ L'' ≤ D * d := by
    rw [htower, mul_comm D]
    exact Nat.mul_le_mul_left _ hdegImpl
  have ht0Impl : y ∘ hConeEquiv ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (hConeEquiv.symm a)
    simpa using this
  have hB := sizesInProof_6 d L L'' coeffInProof_54 (y ∘ hConeEquiv) y'' hrel hΔ ht0Impl
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have hLogHeightIdentity_5 : logHeightFinrank_3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * logHeightFinrank_3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have hFinrankEqFinrankPos_9 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [hLogHeightIdentity_5, htower]
    push_cast
    field_simp
  rw [← hLInProof_4, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB hDPos.le
  have hexpImpl : (d : ℝ) * ((((g * arithmeticAbelianHeights_2 g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * arithmeticAbelianHeights_2 g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [hexpImpl, weightIdentity g hg] at hB'
  linarith

end Arithmetic.AbelianHeights
