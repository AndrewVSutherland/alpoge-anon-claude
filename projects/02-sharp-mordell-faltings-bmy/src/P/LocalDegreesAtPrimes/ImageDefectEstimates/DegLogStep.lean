import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework RadialMetricAction Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralIdentityCondition_7

theorem subEqZero_5 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) : A.B.grpOverPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    A.B.grpOverPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at top
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subIdentity_2, top]
  exact mul_eq_zero_of_right _ hn

theorem degLogEqZero_2 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) : degLog A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero_5 A q n, mul_zero, add_zero]
  exact A.degEqZero

theorem degLogEqZero (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    degLog A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero_4 A q hn, mul_zero, add_zero]
  exact A.degEqZero_2

theorem degLogIdentity (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0)
    (hy : A.RangeStepCondition y) : A.logInProof_2 q n y = -∫ a, degLog A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.grpOverPrimes q (y.step a) n :=
    (L2Filtration.integrableGtStep_3 hy.1 (fun S => A.B.grpOverPrimes q S n) (subEqZero_5 A q n) (subEqZero_4 A q hn)).const_mul _
  have hIntegralClosureMvPolynomial : (A.natDegreeNeEval_2 q).b y n = ∫ a, A.B.grpOverPrimes q (y.step a) n := by
    simp only [(A.natDegreeNeEval_2 q).grpOverIdentity_2 y hy.1 n hn, NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrableGtDeg hy
  simp only [SubmoduleMaskElimMaskData.logInProof_2, SubmoduleMaskElimMaskData.D, degLog, hIntegralClosureMvPolynomial]
  rw [integral_add hd hb, integral_const_mul]
  simp only [SubmoduleMaskElimMaskData.asIdealEqP]
  ring

theorem iocEqRange_2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end PrimesIntegralIdentityCondition_7

open PrimesIntegralIdentityCondition_7 in
theorem degLogStep : PrimesIntegralIdentityCondition_7 := by
  intro A q n y R hn hy hR
  rw [degLogIdentity A q hn hy,
    hR.stepEqIoc (degLog A q n) (degLogEqZero_2 A q n) (degLogEqZero A q hn),
    iocEqRange_2 R fun a => degLog A q n (y.step a)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
