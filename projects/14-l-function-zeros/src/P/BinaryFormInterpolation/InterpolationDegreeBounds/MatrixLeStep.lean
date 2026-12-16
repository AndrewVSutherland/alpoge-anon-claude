module
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubStep
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition.CoeffXPowPushNegTheory

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem matrixLeStep_3 {e : ℕ} (A : M.Sub (Fin e)) (k q : ℕ) :
    A.map (polyMulMatrix ((X : K[X]) ^ k) e q) ≤ (subInProof_25 (0 : M.F) q).step (k : ℝ) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, -, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
  rw [stepIdentity_13, iffEquivIdentity]
  intro j
  rw [L2Filtration.stepEqBot]
  split_ifs with hj
  · exact Submodule.mem_top
  · have hjk : (j : ℕ) < k := by
      push_neg at hj
      exact_mod_cast (by linarith : (((j : ℕ) : ℝ)) < k)
    have h0 : arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) e q) x j = 0 := by
      rw [arithmeticActionEqSum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), zero_smul]
    exact (Submodule.mem_bot K).mpr (funext fun _ => h0)

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition.CoeffXPowPushNegTheory
