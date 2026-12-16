module
public import P.SmallPlaneModels.DifferentialsAndResidues.MapRingHomNum
public import P.SmallPlaneModels.DifferentialsAndResidues.Shift
public import P.SmallPlaneModels.ChartEquations.AevalAevalIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] {M : RedCoordAlgebraMapRedData p k K A} {x y : A} {G : (TruncatedWittVectorCarrier p k)[X][Y]}

theorem aevalAevalIdentity_32 (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.logHeightLeFinrank_3 x = 0)
    (Q : (TruncatedWittVectorCarrier p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (natDegreeMapLeArithmetic G)) ^ p * φ.logHeightLeFinrank_3 (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (derivativeInProof_8 G Q) := by
  have hx : φ.hom x = lamWittVector (M.red x) := by
    rw [uIdentity_16 hφ, φ.hRedIdentity_2]
  have key : ∀ P : (TruncatedWittVectorCarrier p k)[X][Y], φ.logHeightLeFinrank_3 (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (coeffEvalEval P) +
        aevalAeval (M.red x) (M.red y) (derivative (natDegreeMapLeArithmetic P)) ^ p * φ.logHeightLeFinrank_3 y := by
    intro P
    rw [RedAlgebraMapTagRedData.logHeightLeFinrank_3, φ.aevalAevalEqAlgebraMap_5, hx, coeffEqAevalAeval, φ.hRedIdentity_2]
    rfl
  have h0 := key G
  rw [hG, RedAlgebraMapTagRedData.logHeightLeFinrank_3, map_zero, coeffEqZero_9] at h0
  rw [key Q, derivativeInProof_8, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (natDegreeMapLeArithmetic Q))) ^ p * h0

theorem aevalAevalIdentity_17 {d : Derivation k K K} (hd : d M.algebraMapIdentity = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (TruncatedWittVectorCarrier p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.logHeightLeFinrank_3 x' = 0) :
    ψ.logHeightLeFinrank_3 x * aevalAeval (M.red x) (M.red y) (arithmeticGt (natDegreeMapLeArithmetic G) (natDegreeMapLeArithmetic den) (natDegreeMapLeArithmetic num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (numDen_4 G num den) := by
  obtain ⟨φ, hφ⟩ := M.valueEqZero_203 hx
  have hOneLeMul_4 : aevalAeval (M.red x) (M.red y) (natDegreeMapLeArithmetic G) = 0 := by
    rw [← M.redEqAevalAeval, hG, map_zero]
  have e1 := aevalAevalIdentity_32 hG hφ num
  have e2 := aevalAevalIdentity_32 hG hφ den
  have e3Impl := φ.mulEqRed x' (aevalAeval x y den)
  rw [h, M.redEqAevalAeval] at e3Impl
  have e4 : M.red x' * aevalAeval (M.red x) (M.red y) (natDegreeMapLeArithmetic den) =
      aevalAeval (M.red x) (M.red y) (natDegreeMapLeArithmetic num) := by
    rw [← M.redEqAevalAeval, ← M.redEqAevalAeval, ← map_mul, h]
  have e5 := M.subEqRed hd φ ψ x
  have e6 := M.subEqRed hd φ ψ x'
  rw [hφ, sub_zero] at e5
  rw [hψ] at e6
  set g := aevalAeval (M.red x) (M.red y) (derivative (natDegreeMapLeArithmetic G))
  set MvPolynomialIsHomogeneousCondition_2 := aevalAeval (M.red x) (M.red y) (natDegreeMapLeArithmetic den)
  set matrixInProof_2 := aevalAeval (M.red x) (M.red y) (natDegreeMapLeArithmetic num)
  set ξ := M.red x'
  have hl : d matrixInProof_2 = ξ * d MvPolynomialIsHomogeneousCondition_2 + MvPolynomialIsHomogeneousCondition_2 * d ξ := by
    rw [← e4, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := aevalAevalIdentity_3 d hOneLeMul_4 (natDegreeMapLeArithmetic num)
  have hd' := aevalAevalIdentity_3 d hOneLeMul_4 (natDegreeMapLeArithmetic den)
  have e7Impl : aevalAeval (M.red x) (M.red y) (arithmeticGt (natDegreeMapLeArithmetic G) (natDegreeMapLeArithmetic den) (natDegreeMapLeArithmetic num)) *
      d (M.red x) = g * MvPolynomialIsHomogeneousCondition_2 ^ 2 * d ξ := by
    simp only [arithmeticGt, map_sub, map_mul]
    linear_combination MvPolynomialIsHomogeneousCondition_2 * hn - matrixInProof_2 * hd' + g * MvPolynomialIsHomogeneousCondition_2 * hl + g * d MvPolynomialIsHomogeneousCondition_2 * e4
  have hPowIdentity_699 := congrArg (· ^ p) e7Impl
  have hPowIdentity_454 := congrArg (· ^ p) e4
  rw [numDen_4, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (arithmeticGt (natDegreeMapLeArithmetic G) (natDegreeMapLeArithmetic den) (natDegreeMapLeArithmetic num))) ^ p * e5
      + (ψ.logHeightLeFinrank_3 M.coord - φ.logHeightLeFinrank_3 M.coord) * hPowIdentity_699 - g ^ p * MvPolynomialIsHomogeneousCondition_2 ^ p * MvPolynomialIsHomogeneousCondition_2 ^ p * e6 - MvPolynomialIsHomogeneousCondition_2 ^ p * e1
      + matrixInProof_2 ^ p * e2 + g ^ p * MvPolynomialIsHomogeneousCondition_2 ^ p * e3Impl + g ^ p * φ.logHeightLeFinrank_3 (aevalAeval x y den) * hPowIdentity_454

end Arithmetic.CurveReduction
