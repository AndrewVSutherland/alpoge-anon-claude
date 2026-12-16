import P.ResidueGeometry.WittLinearExtensions.SubmoduleZModCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (VectorModPow stableGLModPow basisVec)

theorem namesEmbedding : PrimeNeZeroCondition_11 := by
  intro p _ _ m A _ _ Z hZImpl
  have names : ResidueGeometry.IsUniformLocal fun ω k =>
      isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m) ω :=
    ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGtLocGt (Function.Embedding.refl ℕ) (1 : stableGLModPow p m) (matrixInProof_57 A)
  obtain ⟨g, hg⟩ := ResidueGeometry.conj' names.1 hZImpl.1 (ResidueGeometry.ExportDependsOnTheory.bothInProof names hZImpl)
  have ex : ∃ g : subgroupEquiv, ∀ k, moveVar g (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold actInProof_4
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
