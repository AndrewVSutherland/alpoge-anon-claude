module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq
import P.GaloisReductionEstimates.LiftingModels.ResTop
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.XEqAddLeftInjTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}

theorem submoduleZModEqRes (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) (v : C) :
    S.E.repEqZero S.E.Y ⊞₂ S.E.repEqZero (fun o => (S.E.submoduleZMod_4 v o, S.E.divisorsImage.T₀ o)) = w.resInProof p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.hDivisorsImageIdentity, ← S.prodSingleGt] at hB
  obtain ⟨hX, hIndepIffDivisorsImage, hIndepIffDivisorsImage_2⟩ := indepIff.1 S.E.divisorsImage.valuationIdentity_2
  obtain ⟨hT0Impl, -, hIndepIff_52⟩ := indepIff.1 hIndepIffDivisorsImage
  have hE : IsUniformLocal (pairVariables S.E.divisorsImage.X S.E.divisorsImage.T₀) := indepIff.2 ⟨hX, hT0Impl, hIndepIffDivisorsImage_2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective _ _)⟩
  have hIndepIdentity_84 : Indep (pairVariables S.E.divisorsImage.X S.E.divisorsImage.T₀) S.E.divisorsImage.T₁ := (Indep.elimInProof hIndepIffDivisorsImage_2 hIndepIff_52).1
  have hSubmoduleDistinct : Indep (pairVariables S.E.divisorsImage.X S.E.divisorsImage.T₀) S.E.Y :=
    hIndepIdentity_84.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (S.E.divisorsImage.inrInProof_3 ())
  obtain ⟨-, hsh⟩ := Indep.mvPolynomialDvdAeval hE hSubmoduleDistinct fun y =>
    Equiv.prodCongr (Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) N (S.E.ul v * lieLeNorm (w.linearIndependentMemSubmodule 1) y))) (Equiv.refl carrierInProof_13)
  have hind : Indep S.E.Y (pairVariables (S.E.submoduleZMod_4 v) S.E.divisorsImage.T₀) := hsh.symm
  have pairInProof_27 := (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.res p.1.P) hind).1
  have hc : entropyFiltration (w.A.res p.1.P) (pairVariables S.E.Y (pairVariables (S.E.submoduleZMod_4 v) S.E.divisorsImage.T₀)) =
      entropyFiltration (w.A.res p.1.P) fun o => (S.E.divisorsImage.X o, S.E.divisorsImage.T₀ o, S.E.Y o) := by
    apply leAntisymmSetoidBoundEq
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [pairVariables, NeZeroAlgebraicNumbersCurData.submoduleZMod_4, PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, h1, h2, h3]
    · intro o o' h
      simp only [pairVariables, Prod.mk.injEq] at h
      obtain ⟨hY, hXv, hT⟩ := h
      simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, expIdentity_3, hY] at hXv
      simp only [add_left_inj] at hXv
      simp only [hXv, hT, hY]
  have hr : w.resInProof p (S.B.top w.W) = entropyFiltration (w.A.res p.1.P) fun o => (S.E.divisorsImage.X o, S.E.divisorsImage.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact resIdentity_4 w.toSubmoduleMaskElimMaskData p hB.detLog
  rw [hr, ← hc, pairInProof_27]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.XEqAddLeftInjTheory
