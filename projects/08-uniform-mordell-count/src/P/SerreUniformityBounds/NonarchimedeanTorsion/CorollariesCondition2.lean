module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ArithmeticConditionCondition
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def weierstrassCurve_7 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def IsNonarchimedeanAlgebraicClosure {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-vAdd w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def NumberFieldHeightOneSpectrum_46 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, IsNonarchimedeanAlgebraicClosure w v D

def NumberFieldHeightOneSpectrum_85 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → IsNonarchimedeanAlgebraicClosure w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def NumberFieldWeierstrassCurveCondition_83 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → jInv W ≠ 0 →
    jInv W ≠ 1728 → (weierstrassCurve_7 (jInv W)).Δ ≠ 0 ∧ jInv (weierstrassCurve_7 (jInv W)) = jInv W ∧
      ∃ φ : AlgebraMapCarrier W ≃+ AlgebraMapCarrier (weierstrassCurve_7 (jInv W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (pointsAlgebraicClosure W σ P) = s • pointsAlgebraicClosure (weierstrassCurve_7 (jInv W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : AlgebraMapCarrier W), addOrderOf T = p →
          icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T =
          icoTwoCubic ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) p (φ T)

def AbsoluteValueWeierstrassCurve_11 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → CorollariesCondition_8 v W → 3 ≤ p →
    Function.Injective e → (∀ a, maxMin v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, maxMin v W (e (c • u)) = 1) ∧
        ∀ a b, maxMin v W (e a) = maxMin v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def CorollariesCondition_290 : Prop := AbsoluteValueWeierstrassCurve → AbsoluteValueWeierstrassCurve_11

def AbsoluteValueWeierstrassCurve_10 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → CorollariesCondition_8 v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, maxMin v W (k • T) = 1) →
      1 ≤ v (icoTwoCubic W p T) * v W.b₈ ^ (p - 1)

def NumberFieldWeierstrassCurveCondition_127 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → InjectiveRangeCondition W p e →
    12 * vAdd w (p : F) < -((p : ℤ) ^ 2 - 1) * vAdd w (jInv W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        IsNonarchimedeanAlgebraicClosure w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (jInv W)) ^ (p - 1) ≤
          v (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, pointsAlgebraicClosure W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def CorollariesCondition_438 : Prop :=
  NumberFieldHeightOneSpectrum_46 → NumberFieldHeightOneSpectrum_85 → NumberFieldWeierstrassCurveCondition_83 → AbsoluteValueWeierstrassCurve_11 → AbsoluteValueWeierstrassCurve_10 →
    FInProof_2 → NumberFieldWeierstrassCurveCondition_127

def NumberFieldWeierstrassCurveCondition_136 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → InjectiveRangeCondition W p e →
    12 * vAdd w (p : F) < -((p : ℤ) ^ 2 - 1) * vAdd w (jInv W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ pointsAlgebraicClosure W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, pointsAlgebraicClosure W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def CorollariesCondition_464 : Prop :=
  NumberFieldWeierstrassCurveCondition_127 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → ModularGroupMaxCondition →
    NumberFieldWeierstrassCurveCondition_136

def CorollariesCondition_671 : Prop := NumberFieldWeierstrassCurveCondition_136 → NumberFieldWeierstrassCurveCondition_58

def CorollariesCondition_339 : Prop := NumberFieldWeierstrassCurveCondition_136 → FInProof_2 → NumberFieldWeierstrassCurveCondition_95

end Corollaries
