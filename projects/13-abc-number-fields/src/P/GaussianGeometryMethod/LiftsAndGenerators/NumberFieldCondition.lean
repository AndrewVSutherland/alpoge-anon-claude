import P.GaussianGeometryMethod.LiftsAndGenerators.HeightTransfer

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

def logFinrank_5 (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def arithmeticAllDegreesForm_2 {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z)
    (s : A.idealMvPowerSeries) (Q : ℕ) : A.M.F :=
  C.E.ringHomBound ((s : A.F), (Q : A.F))

structure FinSupportMonomialMvPolynomialData (A : SubmoduleMaskElimMaskData) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.RangeStepCondition (arithmeticAllDegreesForm_2 C s Q) ∧ BinaryForms.IsIntegerStepWithin (arithmeticAllDegreesForm_2 C s Q) (k * R)
  mvPolynomialInProof_4 : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.idealMvPowerSeries) (y : A.M.F),
      A.RangeStepCondition y → BinaryForms.IsIntegerStepWithin y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.idealMvPowerSeries) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.logInProof_2 q ((A.natDegreeNeEval_2 q).isUnitIffEval y) (arithmeticAllDegreesForm_2 C s (q ^ m)) ≤ ∑ v, A.logInProof_2 q ((A.natDegreeNeEval_2 q).isUnitIffEval y) (z v) +
      m * Real.log (q : ℕ) * (radius (arithmeticAllDegreesForm_2 C s (q ^ m)).shiftByNegFirstMoment *
          (∑ v, radius (z v).shiftByNegFirstMoment - radius (arithmeticAllDegreesForm_2 C s (q ^ m)).shiftByNegFirstMoment)) +
      (k + 1) * logInProof_7 c k R H + (k * R : ℝ) ^ 2 * logFinrank_5 A.F
  red : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z), ∃ (f : A.PrImpl → ℝ) (g : Nat.Primes → ℝ), A.BelowInProof f g ∧
    PrimePadicValNatCondition g (2 * (k * R) * (∑ v, A.D (z v) + logInProof_6 c k R H)) ∧
        ∀ (P : A.PrImpl) (s : A.idealMvPowerSeries) (Q : ℕ) (σ : WittVectorSubfieldCarrier P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : WittVectorSubfieldCarrier P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : WittVectorSubfieldCarrier P.1))) →
      dist (A.resInProof P (arithmeticAllDegreesForm_2 C s Q))
        (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤
                 4 * (k * R) * f P

def NumberFieldCondition_14 : Prop := ∀ (A₀ : ArithmeticGaussianGeometry) (d₀ : ArakelovDegree A₀) (F : Type) [Field F] [NumberField F],
    PrimesMatrixCondition A₀ →
  ∃ (B : NumberFieldPrimesPlaceDegData A₀ F) (dg : NumberFieldDegSubDegData d₀ B), FinSupportMonomialMvPolynomialData ⟨F, A₀, d₀, B, dg⟩ 2000

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
