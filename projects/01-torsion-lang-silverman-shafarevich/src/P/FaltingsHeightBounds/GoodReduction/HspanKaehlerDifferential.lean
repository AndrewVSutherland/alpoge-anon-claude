module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubring

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12

theorem hspanKaehlerDifferential : ValuationSubringKaehlerCondition := by
  intro L K _ _ _ g O T hspanImpl hAevalEqAlgebraMap_3 c ω ⟨n, a, u, ha, hω⟩
  classical
  have hCardEqBy_8 : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := hAevalEqAlgebraMap_3 v v.ne_zero
    obtain ⟨b, hb, hD⟩ := hspanImpl _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have hvImpl : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have hDv : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [hvImpl]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [hDv, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB hBeq using fun j i => hCardEqBy_8 (u j i)
  have hdetImpl : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (hdetImpl j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [hBeq, exteriorPowerEqMatrix, smul_smul, Finset.sum_smul]

end Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
