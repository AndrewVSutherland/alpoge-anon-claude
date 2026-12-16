module
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity2
public import P.EllipticGaloisImages.IsogenyMultipliers.RIdentity

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem existsZMod_5 (hF : PeriodPairLatticeCondition) (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) (he₁ : InjectiveRangeCondition_3 W₁ p e₁)
    (he₂ : InjectiveRangeCondition_3 W₂ p e₂) {ω : ℂ} (hMultipliersMembership : ω ∈ multipliersInProof L₁ L₁)
    {toAffinePoint_52 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (toAffineInProof_7 : ∀ z, toAffinePoint_52 (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, matrixZMod_9 e₁ e₁ toAffinePoint_52 ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ multipliersInProof L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (toAffineInProof_6 : ∀ z, Ψ₁ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, matrixZMod_9 e₁ e₂ Ψ₁ ≠ a • 1 + b • matrixZMod_9 e₁ e₁ toAffinePoint_52)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (hEqInProof_55 : τ ω = ω) (hEqInProof_76 : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have hMulIdentity_497 : ∀ z, toAffinePoint_52 (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₁ L₁ (τ ω * z) := by
    simpa only [hEqInProof_55] using toAffineInProof_7
  have hMulIdentity_302 : ∀ z, Ψ₁ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (τ β₁ * z) := by
    simpa only [hEqInProof_76] using toAffineInProof_6
  have commuteInProof_56 := matrixZModIdentity_13 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) hMultipliersMembership toAffineInProof_7 hMulIdentity_497
  have commuteInProof_57 := matrixZModIdentity_13 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ toAffineInProof_6 hMulIdentity_302
  obtain ⟨c, hc⟩ := rIdentity_12 hN commuteInProof_56.symm commuteInProof_57.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← matrixZModIdentity_8 he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end Corollaries
