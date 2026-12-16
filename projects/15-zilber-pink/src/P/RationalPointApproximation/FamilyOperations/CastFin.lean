module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

def mvPolynomialInProof_32 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def arithmeticAllDegreesForm_2 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  onePointData (Finset.univ.image nd) z R s

theorem mvPolynomialIdentity_46 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k)
    {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (v : Fin k) (x : K × K) :
    D.natDegreeNeEval v x = mvPolynomialInProof_32 (existsIsUnitFactorial v) x := by
  simp [BinaryForms.Data.natDegreeNeEval, mvPolynomialInProof_32, hg, matrixIdentity_272]

def castFin {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hfin : ∀ v, A.IsFiniteStepGenerated (y v)) (Hn : ℕ) (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) :
    ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k :=
  { supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy with existsIsUnitFactorial := existsIsUnitFactorial, cast := fun _ => rfl, one := hdetImpl, fin := hfin, H := Hn, bound := hH }

theorem mulIdentity_74 {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) : ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).sumR : ℝ) = k * R := by
  simp [BinaryForms.Data.sumR, supportMonomialData]

theorem unfoldGt_2 {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R) {s : OnePoint ℚ} (hs : (BinaryForms.homogeneousCoords s).1 * p.2 = (BinaryForms.homogeneousCoords s).2 * p.1) :
    arithmeticAllDegreesForm_2 nd z R s = (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz).ringHomBound (atTopElim p) := by
  classical
  unfold arithmeticAllDegreesForm_2
  exact matrixSupportMonomialGt hdetImpl hap hp hoff hnd (fun u => by simp) z hz hs

theorem evalBoundInProof_5 (hA : d.NumberFieldAlgebraMapCondition 2000) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.IsFiniteStepGenerated (z (nd v))) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (BinaryForms.homogeneousCoords s).1 * p.2 = (BinaryForms.homogeneousCoords s).2 * p.1) :
    A.IsFiniteStepGenerated (arithmeticAllDegreesForm_2 nd z R s) ∧ StepCondition (arithmeticAllDegreesForm_2 nd z R s) (k * R) ∧
      (arithmeticAllDegreesForm_2 nd z R s).firstMoment = ∑ v, (z (nd v)).firstMoment ∧
      ∃ evalInProof_2 : Nat.Primes → ℝ, (∀ P, 0 ≤ evalInProof_2 P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, evalInProof_2 P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2) →
          ∀ aEqZero_2 : Fin k → OnePoint (AlgebraicClosureZMod P), (∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (aEqZero_2 v)) = 0) →
          ∀ z' : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F, (∀ v, z' (aEqZero_2 v) = A.reduceFiltration P (z (nd v))) →
          ∀ s' : OnePoint (AlgebraicClosureZMod P), (BinaryForms.homogeneousCoords s').1 * (p.2 : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s').2 * (p.1 : AlgebraicClosureZMod P) →
            dist (A.reduceFiltration P (arithmeticAllDegreesForm_2 nd z R s)) (arithmeticAllDegreesForm_2 aEqZero_2 z' R s') ^ 2 ≤ 4 * k * R * evalInProof_2 P := by
  classical
  set D := supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz with hD
  set E := castFin existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := unfoldGt_2 hdetImpl hap hp hoff hnd z hz hs
  have e1 : (E.sumR : ℝ) = k * R := mulIdentity_74 existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have e3Impl : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have hSupportMonomialIdentity_5 : arithmeticAllDegreesForm_2 nd z R s = D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s) := by
    unfold arithmeticAllDegreesForm_2
    exact rangeConditionSubsetRflGt D _ z R nd (fun u => by simp) (fun v => by rw [mvPolynomialIdentity_46 D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact ArithmeticGaussianGeometry.imageSubset D hfin (atTopElim p)
  · rw [hSupportMonomialIdentity_5, ← e1]
    exact leBotIffLtCeil (BinaryForms.Data.onePointInfty D (supportMonomialNeZero s))
  · rw [hSupportMonomialIdentity_5]
    exact BinaryForms.Data.sumIdentity_3 D (supportMonomialNeZero s)
  · obtain ⟨evalInProof_2, h0, hS, hred⟩ := hA.goodReduction E
    refine ⟨evalInProof_2, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, e3Impl]
      ring_nf
    · intro P hP hAevalEqMulMem aEqZero_2 hToListEqSublist z' hz' s' hs'
      obtain ⟨E', hEImpl⟩ := ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.existsResInt E P hP
      have hg' : ∀ v, E'.g v = intMatrixCast (AlgebraicClosureZMod P) (existsIsUnitFactorial v) := hEImpl.1
      have hp' : ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) ≠ 0 := valueNeZero_106 (P : ℕ) P.2.ne_one hp
      have hoff' : E'.subalgebraMvPolynomial ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [mvPolynomialIdentity_46 E' hg']
        show (existsIsUnitFactorial v 0 0 : AlgebraicClosureZMod P) * (p.1 : AlgebraicClosureZMod P) + (existsIsUnitFactorial v 0 1 : AlgebraicClosureZMod P) * (p.2 : AlgebraicClosureZMod P) ≠ 0
        have h1 : ((existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 : ℤ) : AlgebraicClosureZMod P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)]
          exact hAevalEqMulMem v
        push_cast at h1
        exact h1
      have hb := (hred P E' hEImpl).2 p hoff'
      have hF' : arithmeticAllDegreesForm_2 aEqZero_2 z' R s' = E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
        unfold arithmeticAllDegreesForm_2
        rw [rangeConditionSubsetRflGt E' _ z' R aEqZero_2 (fun u => by simp) (fun v => by rw [mvPolynomialIdentity_46 E' hg']; exact hToListEqSublist v)
          (fun v => by rw [hEImpl.2.1 v, hz' v]; rfl) (fun v => by rw [hEImpl.2.2]; exact le_rfl) s']
        exact cDistinctSupportMonomialEq E' (supportMonomialNeZero s') hoff' hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.sumR : ℝ) * evalInProof_2 P := hb
        _ = 4 * k * R * evalInProof_2 P := by rw [e1]; ring

theorem logBound_71 (hA : d.NumberFieldAlgebraMapCondition 2000) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.IsFiniteStepGenerated (z (nd v))) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (BinaryForms.homogeneousCoords s).1 * p.2 = (BinaryForms.homogeneousCoords s).2 * p.1) :
    d.D (arithmeticAllDegreesForm_2 nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := castFin existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := unfoldGt_2 hdetImpl hap hp hoff hnd z hz hs
  have e1 : (E.sumR : ℝ) = k * R := mulIdentity_74 existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have e3Impl : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.clsInProof E p hp (zeroNeOneMatrix hdetImpl hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, e3Impl]
  ring_nf

end ZeroFreeHalfPlane
