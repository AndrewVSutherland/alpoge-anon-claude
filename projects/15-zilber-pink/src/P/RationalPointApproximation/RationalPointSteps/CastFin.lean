module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData2
import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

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

def quantitativeInProof_3 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem mvPolynomialIdentity_46 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) (f : 𝓞 L →+* K)
    {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (existsIsUnitFactorial v).map f) (v : Fin k) (x : K × K) :
    D.natDegreeNeEval v x = quantitativeInProof_3 f (existsIsUnitFactorial v) x := by
  simp [BinaryForms.Data.natDegreeNeEval, quantitativeInProof_3, hg]

def castFin (w : PairMemDomUpperData L) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hfin : ∀ v, w.RangeStepCondition (y v)) (Hn : ℕ) (hHn : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) : w.SupportMonomialDataMatrixExtData k :=
  { supportMonomialData w existsIsUnitFactorial hdetImpl hap y R hy with
    existsIsUnitFactorial := existsIsUnitFactorial
    cast := fun _ => rfl
    one := hdetImpl
    fin := hfin
    H := Hn
    one_le := hHn
    bound := hH }

theorem mulIdentity_74 (w : PairMemDomUpperData L) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) : ((supportMonomialData w existsIsUnitFactorial hdetImpl hap y R hy).sumR : ℝ) = k * R := by
  simp [BinaryForms.Data.sumR, supportMonomialData]

theorem unfoldGt_2 (w : PairMemDomUpperData L) {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R) {s : OnePoint L} (hs : (BinaryForms.homogeneousCoords s).1 * (p.2 : L) = (BinaryForms.homogeneousCoords s).2 * (p.1 : L)) :
    arithmeticAllDegreesForm_2 nd z R s = (supportMonomialData w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz).ringHomBound ((p.1 : L), (p.2 : L)) := by
  classical
  unfold arithmeticAllDegreesForm_2
  exact matrixSupportMonomialGt w hdetImpl hap hp hoff hnd (fun u => by simp) z hz hs

theorem evalBoundInProof_5 (w : PairMemDomUpperData L) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.RangeStepCondition (z (nd v))) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R)
    (s : OnePoint L) (hs : (BinaryForms.homogeneousCoords s).1 * (p.2 : L) = (BinaryForms.homogeneousCoords s).2 * (p.1 : L)) :
    w.RangeStepCondition (arithmeticAllDegreesForm_2 nd z R s) ∧ StepCondition (arithmeticAllDegreesForm_2 nd z R s) (k * R) ∧
      (arithmeticAllDegreesForm_2 nd z R s).firstMoment = ∑ v, (z (nd v)).firstMoment ∧
      ∃ evalInProof_2 : valuationSubringInProof L → ℝ, (∀ q, 0 ≤ evalInProof_2 q) ∧
        (∀ T : Finset (valuationSubringInProof L), ∑ q ∈ T, evalInProof_2 q * w.logCard q ≤
          2 * k * R * (∑ v, w.heightImpl (z (nd v)) + w.algebraMapInProof * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : valuationSubringInProof L,
          (Pairwise fun v v' => q.1.ι (existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2) ≠ 0) →
          ∀ aEqZero_2 : Fin k → OnePoint (AlgebraicClosureZMod q.1.P), (∀ v, quantitativeInProof_3 q.1.ι (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (aEqZero_2 v)) = 0) →
          ∀ z' : OnePoint (AlgebraicClosureZMod q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (aEqZero_2 v) = w.resInProof q (z (nd v))) →
          ∀ s' : OnePoint (AlgebraicClosureZMod q.1.P), (BinaryForms.homogeneousCoords s').1 * q.1.ι p.2 = (BinaryForms.homogeneousCoords s').2 * q.1.ι p.1 →
            dist (w.resInProof q (arithmeticAllDegreesForm_2 nd z R s)) (arithmeticAllDegreesForm_2 aEqZero_2 z' R s') ^ 2 ≤ 4 * k * R * evalInProof_2 q := by
  classical
  set D := supportMonomialData w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz with hD
  set E := castFin w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz hfin Hn hHn hH with hE
  have hF := unfoldGt_2 w hdetImpl hap hp hoff hnd z hz hs
  have e1 : (E.sumR : ℝ) = k * R := mulIdentity_74 w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have e3Impl : (∑ v, w.heightImpl (E.z v)) = ∑ v, w.heightImpl (z (nd v)) := rfl
  have hPowIdentity_51 : D.subalgebraMvPolynomial ((p.1 : L), (p.2 : L)) := zeroNeOneMatrix w hdetImpl hap hp hoff _ R hz
  have hSupportMonomialIdentity_5 : arithmeticAllDegreesForm_2 nd z R s = D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s) := by
    unfold arithmeticAllDegreesForm_2
    exact rangeConditionSubsetRflGt D _ z R nd (fun u => by simp)
      (fun v => by rw [mvPolynomialIdentity_46 D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.RangeStepCondition (D.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))) := (w.algebraMapInProof_5.node E p Hn hp0 hHn hp₁ hp₂).1
    rwa [BinaryForms.Data.stepIdentityUnusedVariablesEq D hPowIdentity_51] at hN
  · rw [hSupportMonomialIdentity_5, ← e1]
    exact leBotIffLtCeil (BinaryForms.Data.onePointInfty D (supportMonomialNeZero s))
  · rw [hSupportMonomialIdentity_5]
    exact BinaryForms.Data.sumIdentity_3 D (supportMonomialNeZero s)
  · obtain ⟨evalInProof_2, h0, hS, hred⟩ := w.algebraMapInProof_5.goodReduction E
    refine ⟨evalInProof_2, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, e3Impl]
      ring_nf
    · intro q hzHs hSubmoduleMatrixIdentity_5 aEqZero_2 hToListEqSublist z' hz' s' hs'
      let E' : BinaryForms.Data (w.A.res q.1.P).M k :=
        { g := fun v => (existsIsUnitFactorial v).map q.1.ι
          det := fun v => by
            rw [detEqOne _ _ (hdetImpl v)]
            exact one_ne_zero
          pairwise_point_ne := fun v v' hvv' => discrBase _ (hzHs hvv')
          z := fun v => w.resInProof q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).supportMonomialRes_2 (hz v) }
      have hEImpl : E.ResCondition q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have hoff' : E'.subalgebraMvPolynomial (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [mvPolynomialIdentity_46 E' q.1.ι (fun _ => rfl)]
        have h1 := hSubmoduleMatrixIdentity_5 v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (hred q E' hEImpl).2 p hoff'
      have hF' : arithmeticAllDegreesForm_2 aEqZero_2 z' R s' = E'.ringHomBound (q.1.ι p.1, q.1.ι p.2) := by
        unfold arithmeticAllDegreesForm_2
        rw [rangeConditionSubsetRflGt E' _ z' R aEqZero_2 (fun u => by simp)
          (fun v => by rw [mvPolynomialIdentity_46 E' q.1.ι (fun _ => rfl)]; exact hToListEqSublist v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact cDistinctSupportMonomialEq E' (supportMonomialNeZero s') hoff' hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.sumR : ℝ) * evalInProof_2 q := hb
        _ = 4 * k * R * evalInProof_2 q := by rw [e1]; ring

theorem logBound_71 (w : PairMemDomUpperData L) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * (p.1 : 𝓞 L) + existsIsUnitFactorial v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.RangeStepCondition (z (nd v))) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R)
    (s : OnePoint L) (hs : (BinaryForms.homogeneousCoords s).1 * (p.2 : L) = (BinaryForms.homogeneousCoords s).2 * (p.1 : L)) :
    w.heightImpl (arithmeticAllDegreesForm_2 nd z R s) ≤ ∑ v, w.heightImpl (z (nd v)) +
      w.algebraMapInProof * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have hc2Impl : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := castFin w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz hfin Hn hHn hH with hE
  have hF : arithmeticAllDegreesForm_2 nd z R s = E.ringHomBound ((p.1 : L), (p.2 : L)) := by
    rw [unfoldGt_2 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w hdetImpl hap hp.intCast hoff hnd z hz
      (by simpa [hc1, hc2Impl] using hs)]
    simp only [hc1, hc2Impl]
    rfl
  have hPowIdentity_51 : E.subalgebraMvPolynomial ((p.1 : L), (p.2 : L)) := by
    have h := zeroNeOneMatrix (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w hdetImpl hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, hc2Impl] at h
    exact h
  have e1 : (E.sumR : ℝ) = k * R := mulIdentity_74 w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have e3Impl : (∑ v, w.heightImpl (E.z v)) = ∑ v, w.heightImpl (z (nd v)) := rfl
  rw [hF]
  refine (((w.algebraMapInProof_5.multiplicityLeMul E).2 p hp hPowIdentity_51).2).trans (le_of_eq ?_)
  rw [e1, e2, e3Impl]

theorem heightBound_12 (w : PairMemDomUpperData L) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * u + existsIsUnitFactorial v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, quantitativeInProof_3 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.RangeStepCondition (z (nd v))) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R)
    (s : OnePoint L) (hs : (BinaryForms.homogeneousCoords s).1 = (BinaryForms.homogeneousCoords s).2 * (u : L)) :
    w.heightImpl (arithmeticAllDegreesForm_2 nd z R s) ≤ ∑ v, w.heightImpl (z (nd v)) +
      w.algebraMapInProof * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have hAddDistinct_6 : ∀ v, existsIsUnitFactorial v 0 0 * u + existsIsUnitFactorial v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := castFin w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz hfin Hn hHn hH with hE
  have hF : arithmeticAllDegreesForm_2 nd z R s = E.ringHomBound ((u : L), 1) := by
    rw [unfoldGt_2 (p := (u, 1)) w hdetImpl hap isCoprime_one_right hAddDistinct_6 hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have hPowIdentity_51 : E.subalgebraMvPolynomial ((u : L), 1) := by
    have h := zeroNeOneMatrix (p := (u, 1)) w hdetImpl hap isCoprime_one_right hAddDistinct_6 (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.sumR : ℝ) = k * R := mulIdentity_74 w existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have e3Impl : (∑ v, w.heightImpl (E.z v)) = ∑ v, w.heightImpl (z (nd v)) := rfl
  rw [hF]
  refine (((w.algebraMapInProof_5.multiplicityLeMul E).1 u hPowIdentity_51).2).trans (le_of_eq ?_)
  rw [e1, e2, e3Impl]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
