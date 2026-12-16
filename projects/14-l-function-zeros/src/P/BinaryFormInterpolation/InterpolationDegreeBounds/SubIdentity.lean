module
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubStep
import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import P.Framework.SubmoduleSystems.MeasuredSystems.MatrixActionAndDirectSum
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
import P.BinaryFormInterpolation.RationalMapPullbacks.EIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SumAntidiagonalSuccHbdTheory

theorem addIdentity_800 {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (X ⊔ Y) + FiniteMassSubmoduleSystem.rank (X ⊓ Y) = FiniteMassSubmoduleSystem.rank X + FiniteMassSubmoduleSystem.rank Y := by
  have e := RealValuedLattice.val_sup_add_val_inf X Y
  rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq] at e
  exact e

theorem arithmeticActionIdentity_148 {intermediateFieldFrame k q : ℕ} (x : Fin (2 * intermediateFieldFrame) → M.W) (i : Fin (2 * intermediateFieldFrame)) (hi : (i : ℕ) + k < q) :
    arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [arithmeticActionEqSum]
  simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem arithmeticActionEqZero_7 {intermediateFieldFrame k q : ℕ} (x : Fin (2 * intermediateFieldFrame) → M.W) (j : Fin q) (hj : k + 2 * intermediateFieldFrame ≤ (j : ℕ)) :
    arithmeticAction M.W (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) x j = 0 := by
  rw [arithmeticActionEqSum]
  simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem submoduleSystemEqBot_8 {intermediateFieldFrame k q : ℕ} (hAddLeB : k + 2 * intermediateFieldFrame ≤ q) :
    SubmoduleSystem.Sub.comap (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← arithmeticActionIdentity_148 x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [arithmeticActionEqSum]
    simp

theorem subEqBot_24 {intermediateFieldFrame k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * intermediateFieldFrame))).map (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) ⊓
      (subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, stepIdentity_13,
    ZeroFreeHalfPlane.iffUnfoldForallCongr]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * intermediateFieldFrame ≤ (j : ℕ)
    · exact arithmeticActionEqZero_7 x j hj
    · have hpos : ¬ (((k + 2 * intermediateFieldFrame : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * intermediateFieldFrame by omega)
        linarith
      have h := hT j
      rw [L2Filtration.stepEqBot, if_neg hpos, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [arithmeticActionEqSum]
      simp
    · exact Submodule.zero_mem _

theorem stepIdentity_91 {intermediateFieldFrame k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * intermediateFieldFrame))).map (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q)) :
    FiniteMassSubmoduleSystem.rank (Y ⊔ (subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ)) =
      FiniteMassSubmoduleSystem.rank Y + FiniteMassSubmoduleSystem.rank ((subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ)) := by
  have e := addIdentity_800 Y ((subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ))
  have hb : Y ⊓ (subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (subEqBot_24 (intermediateFieldFrame := intermediateFieldFrame) (k := k) (q := q)).le)
  rw [hb, FiniteMassSubmoduleSystem.rank_bot] at e
  linarith

end SumAntidiagonalSuccHbdTheory

theorem subIdentity_97 {intermediateFieldFrame k q : ℕ} (hAddLeB : k + 2 * intermediateFieldFrame ≤ q) (A B : M.Sub (Fin (2 * intermediateFieldFrame))) :
    FiniteMassSubmoduleSystem.rank (subInProof_102 q intermediateFieldFrame k A) - FiniteMassSubmoduleSystem.rank (subInProof_102 q intermediateFieldFrame k A ⊓ subInProof_102 q intermediateFieldFrame k B) =
      FiniteMassSubmoduleSystem.rank A - FiniteMassSubmoduleSystem.rank (A ⊓ B) := by
  set φ := polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q
  set T := (subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * intermediateFieldFrame)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * intermediateFieldFrame))).map φ :=
    fun C => SubmoduleSystem.Sub.monoIdentity φ le_top
  have hkerImpl := SumAntidiagonalSuccHbdTheory.submoduleSystemEqBot_8 (M := M) hAddLeB
  have e1 := SumAntidiagonalSuccHbdTheory.addIdentity_800 (subInProof_102 q intermediateFieldFrame k A) (subInProof_102 q intermediateFieldFrame k B)
  have hsup : subInProof_102 q intermediateFieldFrame k A ⊔ subInProof_102 q intermediateFieldFrame k B = (A ⊔ B).map φ ⊔ T := by
    simp only [subInProof_102]
    rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := SumAntidiagonalSuccHbdTheory.stepIdentity_91 (hU (A ⊔ B))
  have e3Impl : FiniteMassSubmoduleSystem.rank (subInProof_102 q intermediateFieldFrame k B) = FiniteMassSubmoduleSystem.rank (B.map φ) + FiniteMassSubmoduleSystem.rank T := SumAntidiagonalSuccHbdTheory.stepIdentity_91 (hU B)
  have e4 := SumAntidiagonalSuccHbdTheory.addIdentity_800 A B
  rw [ComapEqTruncTheory.subInfBotEq hkerImpl] at e2 e3Impl
  linarith

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition
