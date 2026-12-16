module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev AlgebraMapCarrier (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def pointsAlgebraicClosure (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    AlgebraMapCarrier W →+ AlgebraMapCarrier W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def InjectiveRangeCondition (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def ZModMatrixCondition (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, InjectiveRangeCondition W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    pointsAlgebraicClosure W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def heightOneSpectrumValuation_3 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def heightOneSpectrumCondExp (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : condExp v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def NumberFieldWeierstrassCurveCondition_45 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ ZModMatrixCondition W p → heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def NumberFieldFinrankCondition_225 : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ ZModMatrixCondition W p →
      ht (jInv W) ≤ 85 * heightOneSpectrumCondExp W + A * (1 + log |(discr F : ℝ)|)

def NumberFieldHeightOneSpectrum_82 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv W ∧ (∀ v ∉ S, condExp v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ ZModMatrixCondition W p}.Finite

def UniformCondition_6 : Prop := UniformImpl → NumberFieldFinrankCondition_225 ∧ NumberFieldHeightOneSpectrum_82

noncomputable def icoTwoCubic {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def WeierstrassCurveVariableChange : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def maxMin {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def CorollariesCondition_8 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def AbsoluteValueWeierstrassCurve : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    CorollariesCondition_8 v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = maxMin v W P →
      t = maxMin v W Q → ({maxMin v W (P + Q), maxMin v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def AbsoluteValueWeierstrassCurve_3 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    CorollariesCondition_8 v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (icoTwoCubic W p T) * v W.b₈ ^ (p - 1) ∨ v (icoTwoCubic W p T) ^ p = v W.b₈ ^ (p - 1)

def CorollariesCondition_528 : Prop := AbsoluteValueWeierstrassCurve → AbsoluteValueWeierstrassCurve_3

def AbsoluteValueWeierstrassCurve_4 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (icoTwoCubic W p T)

def NumberFieldWeierstrassCurveCondition_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → icoTwoCubic W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ vAdd w (jInv W) → vAdd w (icoTwoCubic W p T) ≤ 12 * (p - 1) * vAdd w (6 : L)) ∧
        (vAdd w (jInv W) < 0 → vAdd w (icoTwoCubic W p T) ≤ (p - 1) * vAdd w (jInv W) ∨
          p * vAdd w (icoTwoCubic W p T) = -(p - 1) * vAdd w (jInv W))

def CorollariesCondition_620 : Prop := WeierstrassCurveVariableChange → AbsoluteValueWeierstrassCurve_3 → AbsoluteValueWeierstrassCurve_4 → NumberFieldWeierstrassCurveCondition_6

def WeierstrassCurvePeriodPairCondition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), CorollariesCondition_2 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def CorollariesCondition_328 : Prop := PeriodPairLatticeCondition → WeierstrassCurvePeriodPairCondition_2

def PeriodPairLatticeCondition_5 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def CorollariesCondition_294 : Prop := PeriodPairLatticeCondition → PeriodPairLatticeCondition_5

def PeriodPairLatticeCondition_15 : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def WeierstrassCurvePrimeCondition_11 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖icoTwoCubic W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, icoTwoCubic W p T = 1

def CorollariesCondition_564 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → PeriodPairLatticeCondition_5 → PeriodPairLatticeCondition_15 → WeierstrassCurvePeriodPairCondition_3 →
    WeierstrassCurvePrimeCondition_11

def FInProof_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, InjectiveRangeCondition W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), icoTwoCubic _ p (e v) = 1

def CorollariesCondition_578 : Prop := WeierstrassCurvePrimeCondition_11 → FInProof_2

def PrimeSubgroupCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def NumberFieldWeierstrassCurveCondition_93 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : AlgebraMapCarrier W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) →
      heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def CorollariesCondition_666 : Prop := NumberFieldWeierstrassCurveCondition_6 → WeierstrassCurvePrimeCondition_11 → NumberFieldWeierstrassCurveCondition_93

def NumberFieldWeierstrassCurveCondition_88 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T) →
      heightOneSpectrumValuation_3 (jInv W) ≤ 1 / p * ht (jInv W) + C

def CorollariesCondition_664 : Prop := NumberFieldWeierstrassCurveCondition_6 → FInProof_2 → NumberFieldWeierstrassCurveCondition_88

def CorollariesCondition_342 : Prop :=
  FInProof_2 → PrimeSubgroupCondition → NumberFieldWeierstrassCurveCondition_93 → NumberFieldWeierstrassCurveCondition_88 → NumberFieldWeierstrassCurveCondition_45

def NumberFieldWeierstrassCurveCondition_54 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    logTameCond W ≤ heightOneSpectrumValuation_3 (jInv W) + 2 * heightOneSpectrumCondExp W ∧ 0 ≤ heightOneSpectrumCondExp W

def CorollariesCondition_404 : Prop :=
  NumberFieldWeierstrassCurveCondition_45 → NumberFieldWeierstrassCurveCondition_54 → NumberFieldFinrankCondition_145 → NumberFieldFinrankCondition_225 ∧ NumberFieldHeightOneSpectrum_82

def WeierstrassCurveIsCoprimeCondition_3 : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ corollariesInProof_3 W →
    p.Prime → 13 ≤ p → ZModMatrixCondition (W.baseChange ℚ) p

def CorollariesCondition_104 : Prop := NumberFieldWeierstrassCurveCondition_45 → WeierstrassCurveIsGloballyMinimal_3 → WeierstrassCurveIsCoprimeCondition_3

def QualitativeNaturalAbcCondition_9 : Prop := QualitativeNaturalAbc → WeierstrassCurveIsCoprimeCondition_3

end Corollaries
