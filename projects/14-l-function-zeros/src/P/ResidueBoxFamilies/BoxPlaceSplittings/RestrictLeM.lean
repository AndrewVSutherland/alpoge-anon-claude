module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.NeZeroMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem distIdentity_91 (x : w.A.M.F) : dist x 0 = radius x := by
  have h := RadialMetricAction.integrableOnEqIoi x (0 : w.A.M.F)
  rw [iffDistEqZeroDistIdentity.2 rfl, matrixEqZero] at h
  have h' : dist x 0 ^ 2 = radius x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (valueNonneg _) two_ne_zero).1 h'

theorem restrictLeM {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : FamImpl w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (y.Y X) ≤ M)
    {X : MixedSampleSpace → ∀ α, ZMod (q' α)} (hX : IsUniformLocal X) : radius ((restrictImpl 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, modInProof⟩ := isRatLeSqrt (∀ α, ZMod (q α)) hX.1
  have eqvInProof_52 : IsUniformLocal (pairVariables X A) := indepIff.2 ⟨hX, hA, modInProof.symm⟩
  have hIndepIffIdentity_11 : IsUniformLocal (pairVariables A X) := indepIff.2 ⟨hA, hX, modInProof⟩
  have hsh : IsUniformLocal (pairVariables (fun o => zMod_2 (A o) (X o)) X) :=
    IsUniformLocal.mvPolynomialDvdAeval hIndepIffIdentity_11 (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : IsUniformLocal (fun o => zMod_2 (A o) (X o)) := (indepIff.1 hsh).1
  have hcancelImpl : projFixedByStabilizer X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A) = 0 :=
    ArtinLSeries.MatrixDimDimData.xIdentity_27 w.A.toGaussianGeometry hX.1 hA.1 modInProof.symm (matrixCondition_2 (A := w.A) valueEqZero_85) (InvLeInvMulLtMulTheory.submoduleMatrix_12 X) 1
  have hvImpl : (restrictImpl 1 q' y).Y X =
      projFixedByStabilizer X (y.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A) := by
    show (push (famZMod_5 1 q' y)).Y X = _
    rw [pushIdentity _ X A eqvInProof_52]
    rfl
  have prodMulDistribHprod : dist (y.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A) ≤ dist (y.Y (fun o => zMod_2 (A o) (X o))) 0 := by
    have h := ArithmeticProofFramework.RadialMetricAction.distBound (y.Y (fun o => zMod_2 (A o) (X o))) ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((restrictImpl 1 q' y).Y X) 0 ≤ radius (y.Y (fun o => zMod_2 (A o) (X o))) := by
    rw [hvImpl, ← hcancelImpl]
    refine (MatrixTranslateIsSymmPhaseCases.distBound_34 X _ _).trans (prodMulDistribHprod.trans (le_of_eq ?_))
    exact distIdentity_91 _
  rw [← distIdentity_91]
  exact hd.trans (hy _ hB)

end ArtinLSeries.ResidueFamilyEstimates.NeZeroMeasureTheoryTheory
