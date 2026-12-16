module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem detEqOne {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem discrBase {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def supportMonomialData (w : PairMemDomUpperData L) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) : BinaryForms.Data w.W.M k where
  g v := toF (existsIsUnitFactorial v)
  det v := by
    rw [detEqOne _ _ (hdetImpl v)]
    exact one_ne_zero
  pairwise_point_ne v v' hvv' := discrBase _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem zeroNeOneMatrix (w : PairMemDomUpperData L) {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) : (supportMonomialData w existsIsUnitFactorial hdetImpl hap y R hy).subalgebraMvPolynomial ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (existsIsUnitFactorial v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (existsIsUnitFactorial v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem matrixSupportMonomialGt (w : PairMemDomUpperData L) {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((existsIsUnitFactorial v 0 0 : 𝓞 L) : L) * (BinaryForms.homogeneousCoords (nd v)).1 + ((existsIsUnitFactorial v 0 1 : 𝓞 L) : L) * (BinaryForms.homogeneousCoords (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R) {s : OnePoint L} (hs : (BinaryForms.homogeneousCoords s).1 * (p.2 : L) = (BinaryForms.homogeneousCoords s).2 * (p.1 : L)) :
    onePointData N z R s = (supportMonomialData w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz).ringHomBound ((p.1 : L), (p.2 : L)) := by
  rw [rangeConditionSubsetRflGt (supportMonomialData w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (existsIsUnitFactorial v 0 0) * (BinaryForms.homogeneousCoords (nd v)).1 + algebraMap (𝓞 L) L (existsIsUnitFactorial v 0 1) * (BinaryForms.homogeneousCoords (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact cDistinctSupportMonomialEq _ (supportMonomialNeZero s) (zeroNeOneMatrix w hdetImpl hap hp hoff _ R hz) hs

end ZeroFreeHalfPlane.Field.QuantitativeImpl
