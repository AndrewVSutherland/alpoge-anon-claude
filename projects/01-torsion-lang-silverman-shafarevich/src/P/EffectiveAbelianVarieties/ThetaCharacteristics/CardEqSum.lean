import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.ThetaCharacteristics.CardIntermediateField
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace subgroupInProof_3.submoduleMvPowerSeries

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : snocLast} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)}
  {e₀ : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem cNeZero_8 (m : AlgebraicNumbersMatrixIntermediate e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := powNeZero_14 m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.polynomialMvPolynomial] at hb
  exact left_ne_zero_of_mul hb

theorem cardEqSum_10 (m : AlgebraicNumbersMatrixIntermediate e₀ Ω c E θ) (a : Fin 4 → ZmultiplesCarrier n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : toLexInProof n 2, E (subIsSymm (natDegreeEqEval b) (∑ j, a j)) * ∏ i, θ (a i + natDegreeEqEval b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := cardIntermediateField m.sg two_ne_zero a
  simp only [m.polynomialMvPolynomial, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (cNeZero_8 m)) this

end subgroupInProof_3.submoduleMvPowerSeries
