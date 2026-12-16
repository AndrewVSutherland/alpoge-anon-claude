module
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubStep
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition.ValMkNatDegreeXPowTheory

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem subLeStep_2 (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).comap (trunc K n q) ≤ (subInProof_25 (0 : M.F) q).step (n : ℝ) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at hx
  rw [stepIdentity_13, iffEquivIdentity]
  intro j
  rw [L2Filtration.stepEqBot]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, SubmoduleSystem.Sub.subEqTop_6]
    exact Submodule.mem_top
  · rw [if_neg hj, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [arithmeticActionEqSum] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem matrixLeStep_2 (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (hinImpl : i ≤ n) (hnq : n ≤ q) :
    (𝔟.supportMemIdeal g i).map (polyMulMatrix ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.supportMemIdeal g q ⊔ (subInProof_25 (0 : M.F) q).step (n : ℝ) := by
  rw [ComapEqTruncTheory.elimIdentity_2 𝔟 hg, ComapEqTruncTheory.elimIdentity_2 𝔟 hg]
  have h1 : (ComapEqTruncTheory.evalEqZero_34 (ComapEqTruncTheory.chartImpl 𝔟 hg) i).map (polyMulMatrix ((X : K[X]) ^ (n - i)) i n) ≤
      ComapEqTruncTheory.evalEqZero_34 (ComapEqTruncTheory.chartImpl 𝔟 hg) n := by
    have h := ComapEqTruncTheory.powBoundInProof_388 (ComapEqTruncTheory.chartImpl 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * polyMulMatrix ((X : K[X]) ^ (n - i)) i q = polyMulMatrix ((X : K[X]) ^ (n - i)) i n :=
    ComapEqTruncTheory.truncIdentity_4 (by rw [natDegree_X_pow]; omega) n
  have h3 : ((ComapEqTruncTheory.evalEqZero_34 (ComapEqTruncTheory.chartImpl 𝔟 hg) i).map (polyMulMatrix ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (ComapEqTruncTheory.evalEqZero_34 (ComapEqTruncTheory.chartImpl 𝔟 hg) q).map (trunc K n q) := by
    rw [SubmoduleSystem.Sub.hIdentity, h2, ComapEqTruncTheory.truncIdentity_6 _ hnq]
    exact h1
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.algebraMapEqI] at h3
  exact h3.trans (sup_le_sup_left (subLeStep_2 n q) _)

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition.ValMkNatDegreeXPowTheory
