module
public import P.RationalPointApproximation.RationalPointSteps.CastFin
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.BoxShearEstimates.PowBound
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
public import P.RationalPointApproximation.BoxShearEstimates.ExistsIsRatAlgebraMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem resLeSum (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.subalgebraInProof ω)
    (hc : w.algebraMapInProof ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * (p.1 : 𝓞 L) + existsIsUnitFactorial v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (hHn : 1 ≤ Hn) (differentiableOnEqExp : Real.log Hn ≤ S) (hFinrankIdentity : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.algebraMapInProof * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.EvalGtNcardCondition δ fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
        (∀ v, quantitativeInProof_3 (w.ι P hP) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
        (BinaryForms.homogeneousCoords s).1 * (p.2 : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * (p.1 : AlgebraicClosureZMod P) → ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
          dist (w.polynomialIdentity P x) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
  exact GoodReductionSumAttachTheory.existsIsRatAlgebraMap w ω hS hω hc hδ hδ₁ existsIsUnitFactorial hdetImpl hap hH hp hoff hHn differentiableOnEqExp hFinrankIdentity hy hρ hB
    hΛ

end ZeroFreeHalfPlane.Field.QuantitativeImpl
