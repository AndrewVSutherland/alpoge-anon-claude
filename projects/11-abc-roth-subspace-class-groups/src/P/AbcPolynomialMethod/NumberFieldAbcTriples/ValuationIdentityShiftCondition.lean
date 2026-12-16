import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldFinrankCondition
import P.AbcPolynomialMethod.MonicCurveModels.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialTotalDegreeCondition
import P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial2
import P.AbcPolynomialMethod.CurveHouseBounds.Factorial
import P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition

namespace ExplicitBounds.CurveHeights
open Arithmetic
open D E

def factorialBlockSize : ℕ → ℕ → ℕ → ℕ := CurvesImpl.factorialInProof_104 CurvesImpl.arithmeticInProof_37
def blockSizeMax (a N d : ℕ) : ℕ := DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 (CurvesImpl.explicitBoundsCurves_2
    a N d)

end ExplicitBounds.CurveHeights

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic
open E ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Field
open NumberField Polynomial D
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def NumberFieldFinrankCondition_130 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * CurvesImpl.abcStatementLam G α β lam < AbcStatement.ht t → (J₀ : ℝ) ≤
        AbcStatement.ht t →
    ∃ (J : ℝ) (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (realInProof_74 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ realInProof_74 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ realInProof_74 * CurvesImpl.explicitBoundsCurves_3 a l * J ∧ realInProof_74 *
          CurvesImpl.explicitBoundsCurves_3 a l ≤ 1 / 5) ∧
      (∀ i, (CurvesImpl.mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).totalDegree ≤ CurvesImpl.explicitBoundsCurves_2 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((CurvesImpl.mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (CurvesImpl.mvPolynomialInProof_122 matrixSubmoduleZMod m0 i) = 0) ∧
      intLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * CurvesImpl.explicitBoundsCurves a N * realInProof_74 : ℝ) + 1 / CurvesImpl.explicitBoundsCurves_2 a N d ≤
          (CurvesImpl.explicitBoundsCurves a N + 1 : ℕ) * (intLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ intLogHeight M ≤ CurvesImpl.explicitBoundsCurves_2 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
          CurvesImpl.explicitBoundsCurves_2 a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (mvPolynomialInProof_1020 : subringInProof_4 (PrimeFieldClosure p)), CurvesImpl.MvPolynomialMonicMonicWittVectorData_2 a N (matrixSubmoduleZMod.map
            (MvPolynomial.map σ)) ∧
          CurvesImpl.SubringLamOneLeWittVectorData a N ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map
              CurvesImpl.wittVector_23)) α' β' mvPolynomialInProof_1020 ∧
          MvPolynomial.eval ![0, 1] (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map
              CurvesImpl.wittVector_23))
            (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map
                CurvesImpl.wittVector_23)))) ≠ 0 ∧
          MvPolynomial.eval ![CurvesImpl.wittVector_23 (σ (z 0)), CurvesImpl.wittVector_23 (σ (z 2))]
            (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map CurvesImpl.wittVector_23))
              (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  CurvesImpl.wittVector_23)))) ≠ 0 ∧
          CurvesImpl.wittVector_23 (σ (z 0)) ≠ 0 ∧ CurvesImpl.wittVector_23 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (CurvesImpl.mvPolynomialInProof_122 (matrixSubmoduleZMod.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section NumberFieldLogHeightCondition
def SizeDepthCondition : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → blockSizeMax a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ IntegerPointReduction.explicitBounds_17 (blockSizeMax a N d) ∧
      2 * IntegerPointReduction.explicitBounds_17 (blockSizeMax a N d) + 2 ≤ (15 * a * N * d) ^ 288
def ValuationIdentityShiftCondition : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → factorialBlockSize a N d ≤
    (15 * a * N * d) ^ 40
end NumberFieldLogHeightCondition

end ExplicitBounds.CurveHeights
