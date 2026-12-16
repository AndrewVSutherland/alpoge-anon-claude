module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition
public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def IsAlgClosedCharZeroCondition_21 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def AlgebraicClosureWeierstrassCurve : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def CorollariesCondition_421 : Prop := IsAlgClosedCharZeroCondition_21 → AlgebraicClosureWeierstrassCurve

def PrimeCardCondition_2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def CorollariesCondition_476 : Prop :=
  WeierstrassCurveBaseChangeCondition → AlgebraicClosureWeierstrassCurve → PrimeCardCondition_2 → WeierstrassCurvePrimeCondition_11 → FInProof_2

def NumberFieldHeightOneSpectrum_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => vAdd v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(vAdd v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def WeierstrassCurveToAffineCondition_8 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      icoTwoCubic W p T' = icoTwoCubic W p T

def NumberFieldWeierstrassCurveCondition_77 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : AlgebraMapCarrier W),
    p.Prime → addOrderOf T = p → (∀ σ, pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T

def CorollariesCondition_349 : Prop := WeierstrassCurveBaseChangeCondition → WeierstrassCurveToAffineCondition_8 → NumberFieldWeierstrassCurveCondition_77

def NumberFieldWeierstrassCurveCondition_112 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : AlgebraMapCarrier W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (jInv W)‖ * ‖σ ρ‖

def CorollariesCondition_396 : Prop := WeierstrassCurveBaseChangeCondition → WeierstrassCurveToAffineCondition_7 → NumberFieldWeierstrassCurveCondition_112

def NumberFieldPrimeCondition_30 : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, VAddCondition_3 p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      heightOneSpectrumValuation_3 j ≤ 2 / (p + 1) * ht j + C

def CorollariesCondition_487 : Prop := NumberFieldHeightOneSpectrum_6 → NumberFieldPrimeCondition_30

def NumberFieldHeightOneSpectrum_92 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, vAdd w (algebraMap F L x) = e * vAdd v x) ∧ (IsGalois F L → e ∣ finrank F L)

def NumberFieldWeierstrassCurveCondition_98 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : AlgebraMapCarrier W),
    (∀ σ ∈ L.fixingSubgroup, pointsAlgebraicClosure W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def NumberFieldWeierstrassCurveCondition_78 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), vAdd v (jInv W) < 0 → (p : ℤ) ∣ vAdd v (jInv W) ∨
        -((p : ℤ) ^ 2 - 1) * vAdd v (jInv W) ≤ 12 * vAdd v (p : F)

def CorollariesCondition_420 : Prop :=
  WeierstrassCurveBaseChangeCondition → NumberFieldHeightOneSpectrum_92 → NumberFieldWeierstrassCurveCondition_98 → NumberFieldWeierstrassCurveCondition_6 → FInProof_2 → NumberFieldWeierstrassCurveCondition_78

def NumberFieldPrimeCondition_19 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), vAdd v j < 0 → (p : ℤ) ∣ vAdd v j ∨
      -((p : ℤ) ^ 2 - 1) * vAdd v j ≤ 12 * vAdd v (p : F)) →
      heightOneSpectrumValuation_3 j ≤ 1 / p * ht j + C

def CorollariesCondition_73 : Prop := NumberFieldHeightOneSpectrum_6 → NumberFieldPrimeCondition_19

def NumberFieldWeierstrassCurveCondition_68 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W), InjectiveRangeCondition W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        pointsAlgebraicClosure W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def NumberFieldAlgebraicNumbersCondition_13 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def CorollariesCondition_385 : Prop := NumberFieldWeierstrassCurveCondition_68 → NumberFieldAlgebraicNumbersCondition_13 → CorollariesCondition_342

def IsCoprimeLogCondition_4 : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (naturalRadical b.natAbs) ≤ heightOneSpectrumValuation_3 ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def CorollariesCondition_462 : Prop := IsCoprimeLogCondition_4 → CorollariesCondition_104

end Corollaries
