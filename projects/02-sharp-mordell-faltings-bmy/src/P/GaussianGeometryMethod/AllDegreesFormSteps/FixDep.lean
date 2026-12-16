import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

namespace DepForAllDataCondition

theorem arithmeticEq_10 {F' : Type} [Field F'] (B : GaussianGeometry F') (g : subgroupEquiv)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.actFiltration g (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement S := by
  refine L2Filtration.ext (funext fun c => ?_)
  rw [GaussianGeometry.stepEqAct, L2Filtration.stepEqBot_2]
  split_ifs
  · simp
  · exact hS
  · simp

theorem powBoundInProof_764 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {α : Type} (x : submoduleInProof_6 α)
    (heightLeFinrank : subalgebraMvPolynomial_2 x ≤ K.Q) :
    (subalgebraMvPolynomial_2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (subalgebraMvPolynomial_2 x : ℝ) ≤ K.Q := by exact_mod_cast heightLeFinrank
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.powStrictBound_2 32) (hK.relLe (by norm_num))
  have e₂ : (subalgebraMvPolynomial_2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (subalgebraMvPolynomial_2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (subalgebraMvPolynomial_2 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.powIdentity_15 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.powBoundInProof_20 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have hPowEqOneDivPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.powStrictBound_2 31)
  rw [e₅]
  linarith

end DepForAllDataCondition

open DepForAllDataCondition in
theorem fixDep : DepConditionCondition_22 := by
  intro _ fix liouvilleInProof_8 liouvilleInProof_7 A n ι _ _ K dep τ a hK hS V x hx heightLeFinrank
  have hat : x.ForAllDataInProof fun i => a.submoduleInProof_47 (V.val i) (V.valuationBound_2 i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    submoduleInProof_6.ForAllDataInProof.mono (fun i hi => ((liouvilleInProof_7 a hK hS V).2 i hi).1) hx
  have hc : subalgebraMvPolynomial_2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.powBoundInProof_13 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((subalgebraMvPolynomial_2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegImpl, B, hB, hDepGtIdentity⟩ := (liouvilleInProof_8 a hK hS).1 V.val V.valuationBound_2 _ _ x hat hc
  have hfix : SubgroupEquivLocCondition (K := K) (dep := dep) fun P E => x.eval fun i => V.valuationBound_2 i P E :=
    (fix K dep).2 V.valuationBound_2 x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.valueNonneg_10) hdim), fun P hP logHeightInProof_8 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.valuePos_12.le
    linarith
  have hd := hDepGtIdentity P hP logHeightInProof_8
  refine ⟨(N : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval fun i => V.valuationBound_2 i P E), fun h hh => ?_, ?_⟩
  · change (A.finrankBound P).actFiltration h _ = _
    rw [GaussianGeometry.subgroupEquivNatAbsEq, arithmeticEq_10 _ h (hfix P hP E hE.1 h hh)]
  · rw [SubmoduleMaskElimMaskData.resIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity, SubmoduleMaskElimMaskData.resEqRed_2, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (L2Filtration.ofLatticeElement (A.polynomialIdentity P (x.eval V.val))) (L2Filtration.ofLatticeElement (x.eval fun i => V.valuationBound_2 i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory.distIdentity_19]
      exact (hd E hE).trans (powBoundInProof_764 hK x heightLeFinrank)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.powStrictBound_2 15)).le
    have h₁ := dist_nonneg (x := L2Filtration.ofLatticeElement (A.polynomialIdentity P (x.eval V.val)))
      (y := L2Filtration.ofLatticeElement (x.eval fun i => V.valuationBound_2 i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (L2Filtration.ofLatticeElement (A.polynomialIdentity P (x.eval V.val)))
      (L2Filtration.ofLatticeElement (x.eval fun i => V.valuationBound_2 i P E)) = δ at key h₁ ⊢
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
