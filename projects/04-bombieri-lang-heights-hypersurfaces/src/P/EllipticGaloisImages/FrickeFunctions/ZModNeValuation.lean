module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.ValuationEqOne

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem zModNeValuation
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (extInProof_6 : PrimeZModCondition_4) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition) (hJImpl : PeriodPairCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hj : 0 ≤ vAdd v (jInv W)) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
      w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  set e₀ : Fin 2 → ZMod p := ![1, 0] with he₀
  set e₁ : Fin 2 → ZMod p := ![0, 1] with he₁
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h₀ : e₀ ≠ 0 := fun h => h1 (by simpa [he₀] using congrFun h 0)
  have h₁ : e₁ ≠ 0 := fun h => h1 (by simpa [he₁] using congrFun h 1)
  have h₀₁ : e₀ ≠ e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  have hXRep : e₀ ≠ -e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  set X : (Fin 2 → ZMod p) → L := fun a => (P.e a).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have hD0 : w.valuation L D ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (pow_ne_zero _ ((map_ne_zero _).2 hΔ))
  by_contra hNeInProof
  push Not at hNeInProof
  have hlt : ∀ a, a ≠ 0 → w.valuation L (X a ^ 12) < w.valuation L D := by
    intro a ha
    have h := lt_of_le_of_ne (valuationLeOne_15 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp
      hζ P hwv hValuationEqOne_2 hj a ha) (hNeInProof a ha)
    rw [map_div₀] at h
    calc w.valuation L (X a ^ 12)
        = w.valuation L (X a ^ 12) / w.valuation L D * w.valuation L D := by
          rw [div_mul_cancel₀ _ hD0]
      _ < 1 * w.valuation L D := mul_lt_mul_of_pos_right h (zero_lt_iff.2 hD0)
      _ = w.valuation L D := one_mul _
  have hU := valuationEqOne_24 withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp hζ P hwv hValuationEqOne_2 hj
    e₀ e₁ h₀ h₁ h₀₁ hXRep
  have hsub : (P.e e₀).xRep 0 - (P.e e₁).xRep 0 = X e₀ - X e₁ := by
    simp only [hX]; ring
  rw [hsub, map_div₀, div_eq_one_iff_eq hD0] at hU
  have hmax := Valuation.map_sub (w.valuation L) (X e₀) (X e₁)
  rw [map_pow] at hU
  rcases le_total (w.valuation L (X e₀)) (w.valuation L (X e₁)) with h | h
  · rw [max_eq_right h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₁ h₁) (not_lt.2 this)
  · rw [max_eq_left h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₀ h₀) (not_lt.2 this)

end Corollaries
