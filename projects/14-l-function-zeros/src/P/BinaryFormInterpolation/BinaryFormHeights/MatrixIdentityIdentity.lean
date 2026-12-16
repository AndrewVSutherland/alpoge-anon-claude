module

public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.EquivSumCongr
public import P.BinaryFormInterpolation.BinaryFormHeights.MulEqSub
public import P.BinaryFormInterpolation.BinaryFormHeights.SubSupportMonomialCondition

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem supportMonomialToExt_2 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.RangeStepCondition (z v)) (b : ℕ) : h.W.IsStepGenerated (subInProof_38 h z b) :=
  OptionEquivSumPUnitIffTrueTheory.supportMonomial_9 h.toExt _ fun p => (hf p.1).2 _

theorem submoduleSystemComap {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.RangeStepCondition (z v)) (b : ℕ) :
    h.W.IsStepGenerated (subEvalIdentity h E z b) :=
  SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.comap _ (supportMonomialToExt_2 h z hf b))

theorem matrixIdentityIdentity_22 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, BinaryForms.IsIntegerStepWithin (u v) b) (hf : ∀ v, h.RangeStepCondition (u v)) :
    matrixIdentity_10 h E u (2 * b) = matrixIdentity_10 h E u b := by
  obtain ⟨hBot, hV⟩ := LeBotIffAntiTheory.mulEqSub_10 h u b hu
  obtain ⟨equivPerm_18, hG⟩ := LeBotIffAntiTheory.mulEqSub_8 h E h₀ u b hu
  have hComapSubmoduleIdentity := supportMonomialToExt_2 h u hf b
  have mvPolynomialEval_5 := submoduleSystemComap h E u hf b
  unfold matrixIdentity_10
  rw [hV, hG, h.matrixIdentity_135 hBot _ (SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.bot _) (SubmoduleSystem.GeneratedBy.directSumSubmodules hComapSubmoduleIdentity (SubmoduleSystem.GeneratedBy.top _))),
    h.matrixIdentity_135 equivPerm_18 _ (SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top _) (SubmoduleSystem.GeneratedBy.directSumSubmodules mvPolynomialEval_5 (SubmoduleSystem.GeneratedBy.bot _))),
    h.directSumSubmodulesEqAdd_2 _ _ (SubmoduleSystem.GeneratedBy.bot _) (SubmoduleSystem.GeneratedBy.directSumSubmodules hComapSubmoduleIdentity (SubmoduleSystem.GeneratedBy.top _)), h.directSumSubmodulesEqAdd_2 _ _ hComapSubmoduleIdentity (SubmoduleSystem.GeneratedBy.top _),
    h.directSumSubmodulesEqAdd_2 _ _ (SubmoduleSystem.GeneratedBy.top _) (SubmoduleSystem.GeneratedBy.directSumSubmodules mvPolynomialEval_5 (SubmoduleSystem.GeneratedBy.bot _)), h.directSumSubmodulesEqAdd_2 _ _ mvPolynomialEval_5 (SubmoduleSystem.GeneratedBy.bot _)]
  simp only [h.subEqZero_7, h.subEqZero_8]
  ring

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
