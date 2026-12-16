module

public import P.GaloisReductionEstimates.EquivariantFamilies.FoldrToList
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity3
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.ToEmbeddingMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem famGt_12 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → FamImpl w (ZMod q')) :
    CondSuccCondition (FamImpl.smul (10 * r : ℝ≥0)⁻¹ (comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 fun _ : σ × Fin (r + 1) => q')
        (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : σ × Fin (r + 1) => q'))
        (FamImpl.productSubmodules fun φ => FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun β : Unit × Fin (r + 1) => F φ β.2))))
      (FamImpl.productSubmodules fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hMulEqE := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), IsPolarToInvariants ((F α.1 α.2).Y fun o => X o α) ∧
      IsFixedByStabilizer (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨matrixCondition_4 w.A.prod ((F α.1 α.2).mean _ (hMulEqE.1 α)), (F α.1 α.2).fix _ (hMulEqE.1 α)⟩
  obtain ⟨K, hK, hExpBound_11, -⟩ := matrixConditionMembership hMulEqE.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • boxSum Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      boxSum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (boxSum Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (boxSum Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      boxSum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • boxSum Finset.univ fun φ : σ =>
        boxSum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (IndepIsDenseTheory.spanIdentity_3 _ _ _).symm
  have hs := ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory.spanIdentity_89 hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => hExpBound_11 (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (boxSum Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      boxSum Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, IndepIsDenseTheory.spanIdentity_7 hK e.toEmbedding (fun i _ => hExpBound_11 _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end ArtinLSeries.RampProfiles.ToEmbeddingMeanTheory
