module
public import P.EffectiveHeightBounds.ExplicitConeBounds.ConeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma Cone.CardEqnCondition.hspanHcard_3 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.CardEqnCondition s)
    (hsN : s ≤ N) : 𝒞.CardEqnCondition N := by
  have hZImpl : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨rangeEqTop, q, hspanImpl, hcard, submoduleSpanInProof_54, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, hConeMemRange⟩ := h
  refine ⟨rangeEqTop, q, hspanImpl, hcard.trans hsN,
    fun G hG => ⟨(submoduleSpanInProof_54 G hG).1.trans hsN, fun a => ((submoduleSpanInProof_54 G hG).2 a).trans hZImpl⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans hZImpl⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans hZImpl⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans hZImpl⟩,
    fun α i => ⟨(hConeMemRange α i).1.trans hsN, fun a => ((hConeMemRange α i).2 a).trans hZImpl⟩⟩

private lemma Cone.CardEqnCondition.sBound_21 {𝒞 : Cone} {s : ℕ} (h : 𝒞.CardEqnCondition s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma mulIdentity_1381 (g : ℕ) (hg : 2 ≤ g) :
    ((g * arithmeticAbelianHeights_2 g - 2 : ℕ) : ℝ) = (g : ℝ) * arithmeticAbelianHeights_2 g - 2 := by
  have h2 : 2 ≤ g * arithmeticAbelianHeights_2 g := by
    have : 1 ≤ arithmeticAbelianHeights_2 g := by unfold arithmeticAbelianHeights_2; omega
    nlinarith
  push_cast [h2]
  ring

private lemma gLeAdd_2 (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem hsizeValue : ConeConditionCondition_11 := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, hMBound_12⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, intermediateFieldInProof_131, hsize, midInProof_2⟩ := hMBound_12 M hM hdvd
  have hg0 : 0 < g := by omega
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
    hA 𝒞 g M (G (g + M)) intermediateFieldInProof_131 hsize τ hτ reflInProof_10 L (i.comp (algebraMap L L')) y hy'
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
  have coeffInProof_54 : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [htower, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ hdegImpl
  have ht0Impl : y ∘ hConeEquiv ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (hConeEquiv.symm a)
    simpa using this
  have hk : arithmeticAbelianHeights_2 g ≤ G (g + M) := intermediateFieldInProof_131.1 ▸ hsize.sBound_21
  obtain ⟨h1, h2, h3⟩ := gLeAdd_2 (G (g + M)) g (arithmeticAbelianHeights_2 g) hk
  have hB := hS 𝒞 g (g * arithmeticAbelianHeights_2 g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.hspanHcard_3 h1) hg0 h2 h3 (hbG.trans h1) midInProof_2
    (F (G (g + M)) * d) n h1 L L'' coeffInProof_54 (y ∘ hConeEquiv) y'' hrel hΔ ht0Impl
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have hLogHeightIdentity_5 : logHeightFinrank_3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * logHeightFinrank_3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have hFinrankEqFinrankPos_9 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [hLogHeightIdentity_5, htower]
    push_cast
    field_simp
  rw [← hLInProof_4, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB hDPos.le
  have hexpImpl : (d : ℝ) * ((((g * arithmeticAbelianHeights_2 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * arithmeticAbelianHeights_2 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [hexpImpl, mulIdentity_1381 g hg] at hB'
  linarith

end Arithmetic.AbelianHeights
