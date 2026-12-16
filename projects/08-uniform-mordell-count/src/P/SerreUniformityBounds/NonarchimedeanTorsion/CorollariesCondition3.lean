module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition6
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Module WeierstrassCurve
open scoped Classical

noncomputable def xRepInProof {L : Type} [Field L] (W : WeierstrassCurve L) (δ : L)
    (P : W.toAffine.Point) : L :=
  (36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2

def FixingSubgroupCondition {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  σ ∈ K.fixingSubgroup ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

def AbsoluteValueWeierstrassCurve_7 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
      v (icoTwoCubic W p T) =
        ∏ k ∈ Finset.Ico 1 p, max 1 (v (xRepInProof W δ (k • T))) ^ 6

def NumberFieldWeierstrassCurveCondition_85 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W), W.Δ ≠ 0 → 5 ≤ p → FiniteDimensional F K →
    w.valuation F (p : F) < 1 → IsNonarchimedeanAlgebraicClosure w v D → InjectiveRangeCondition W p e →
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), icoTwoCubic _ p (e a) = 1 →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 →
      pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) →
    (∀ T : AlgebraMapCarrier W, addOrderOf T = p →
      1 ≤ v (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T)) →
    12 * finrank F K * finrank ℚ F < p →
      ∃ T : AlgebraMapCarrier W, addOrderOf T = p ∧
        v (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T) ≤ 1

def AbsoluteValueWeierstrassCurve_5 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
    (∀ k ∈ Finset.Ico 1 p, v (xRepInProof W δ (k • T)) ≤ 1) →
    ∀ a b : ℤ, a • T ≠ 0 → b • T ≠ 0 →
      v (xRepInProof W δ (a • T) - xRepInProof W δ (b • T)) < 1 →
        a • T = b • T ∨ a • T = -(b • T)

def NumberFieldWeierstrassCurveCondition_111 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (δ : AlgebraicClosure F) (p : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) (c : ℤ),
    IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : AlgebraicClosure F) < 1 →
    δ ^ 12 = (W.baseChange (AlgebraicClosure F)).Δ → (∀ x, v x ≤ 1 → v (σ x - x) < 1) →
    pointsAlgebraicClosure W σ P = c • P → v (xRepInProof (W.baseChange (AlgebraicClosure F)) δ P) ≤ 1 →
      v (xRepInProof (W.baseChange (AlgebraicClosure F)) δ ((c ^ 6) • P) -
        xRepInProof (W.baseChange (AlgebraicClosure F)) δ P) < 1

def NumberFieldWeierstrassCurveCondition_138 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (T : AlgebraMapCarrier W),
    W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K → w.valuation F (p : F) < 1 →
    IsNonarchimedeanAlgebraicClosure w v D →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 →
      pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) → addOrderOf T = p →
    (∀ σ, FixingSubgroupCondition K v σ → ∃ c : ℤ, pointsAlgebraicClosure W σ T = c • T ∧ (c : ZMod p) ^ 12 = 1) →
      p - 1 ≤ 6 * finrank F K * finrank ℚ F

def CorollariesCondition_283 : Prop :=
  AbsoluteValueWeierstrassCurve_7 → NumberFieldWeierstrassCurveCondition_85 → AbsoluteValueWeierstrassCurve_5 → NumberFieldWeierstrassCurveCondition_111 →
    NumberFieldWeierstrassCurveCondition_138 → NumberFieldHeightOneSpectrum_46 → FInProof_2 → NumberFieldWeierstrassCurveCondition_87

def NumberFieldIntermediateField_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (p : ℕ) (ζ : AlgebraicClosure F),
    p.Prime → FiniteDimensional F K → w.valuation F (p : F) < 1 → IsNonarchimedeanAlgebraicClosure w v D →
    IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, FixingSubgroupCondition K v σ ∧ σ ζ = y}.ncard

def CorollariesCondition_286 : Prop :=
  NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → ModularGroupMaxCondition → NumberFieldIntermediateField_22 →
    NumberFieldWeierstrassCurveCondition_138

def NumberFieldIntermediateField_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)), FiniteDimensional F K →
    IsNonarchimedeanAlgebraicClosure w v D → ∀ x : AlgebraicClosure F,
      ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
        (∀ y, y ∈ s ↔ ∃ σ, FixingSubgroupCondition K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
          v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c)

def CorollariesCondition_445 : Prop := NumberFieldIntermediateField_19 → NumberFieldIntermediateField_22

end Corollaries
