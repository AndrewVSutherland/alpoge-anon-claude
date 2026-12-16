module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.DistLeSqrt
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q elimInProof_9 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero elimInProof_9]
    (y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (y₀ : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9))
    (y₁ : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)) (A : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)
    (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)
    (hU : IsUniformLocal fun o => (A o, (B' o, Z o))) :
    conePairing (y.Y A ⊞₂ (y₀.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) (y.Y A ⊞₂ y₁.Y (fun o => zMod_2 (B' o) (Z o))) = radius (y.Y A) ^ 2 + conePairing (y₀.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') (y₁.Y (fun o => zMod_2 (B' o) (Z o))) ∧
      conePairing (y.Y A ⊞₂ (y₀.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) (y.Y A) = radius (y.Y A) ^ 2 ∧
      conePairing (y.Y (fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) (y.Y (fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o)))) = radius (y.Y (fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o)))) ^ 2 ∧
      radius (y.Y (fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o)))) = radius (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := indepIff.1 hU
  obtain ⟨hB, hZImpl, -⟩ := indepIff.1 hV
  have hBZ : IsUniformLocal fun o => zMod_2 (B' o) (Z o) :=
    addGt_25 (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : IsUniformLocal fun o => (zMod_2 (A o) (zMod_2 (B' o) (Z o)), (B' o, Z o)) := by
    refine IsUniformLocal.surjectiveHasRightInverse hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [zMod_2] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := indepIff.1 hU'
  have hValuationSubringEqRangeStep : IsDeterminedBy Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have specInProof_3 : IsDeterminedBy B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have hSubmoduleMatrixEqSpec : IsDeterminedBy (fun o => zMod_2 (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : IsFixedByStabilizer (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') :=
    (submoduleMatrixIsClosed _).1.box _ (_root_.ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 hValuationSubringEqRangeStep (y₀.fix Z hZImpl)) _ (_root_.ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 specInProof_3 (submoduleMatrix_3 hB.1))
  have ht : IsFixedByStabilizer (fun o => (B' o, Z o)) (y₁.Y fun o => zMod_2 (B' o) (Z o)) :=
    _root_.ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 hSubmoduleMatrixEqSpec (y₁.fix _ hBZ)
  have h0 : IsFixedByStabilizer (fun o => (B' o, Z o)) (0 : w.A.M.F) := (submoduleMatrixIsClosed _).1.zero
  have hAuxBnd : IsPolarToInvariants (y.Y A) := matrixCondition_4 w.A.prod (y.mean A hA)
  have hMatrixConditionIdentity_45 : IsPolarToInvariants (y.Y A ⊞₂ y.Y A) := matrixCondition_4 w.A.prod (by rw [L2Filtration.addIdentity, y.mean A hA, add_zero])
  have hMatrixConditionIdentity_2 : IsPolarToInvariants (y.Y fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o))) := matrixCondition_4 w.A.prod (y.mean _ hA')
  have hMatrixConditionGt_2 : IsPolarToInvariants ((y.Y fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o))) ⊞₂
      (y.Y fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o)))) :=
    matrixCondition_4 w.A.prod (by rw [L2Filtration.addIdentity, y.mean _ hA', add_zero])
  have specInProof := y.fix A hA
  have hFixIdentity := y.fix _ hA'
  refine ⟨?_, ?_, ?_, hXEqvEq y _ _ hA' hA⟩
  · rw [(distIdentity_2 hI hAuxBnd hAuxBnd hMatrixConditionIdentity_45 specInProof specInProof hs ht).2.1, matrixEqPow]
  · have := (distIdentity_2 hI hAuxBnd hAuxBnd hMatrixConditionIdentity_45 specInProof specInProof hs h0).2.1
    rwa [boxEqTop, matrixIdentity _ (0 : w.A.M.F), matrixEqZero_2, add_zero, matrixEqPow] at this
  · have := (distIdentity_2 hI' hMatrixConditionIdentity_2 hMatrixConditionIdentity_2 hMatrixConditionGt_2 hFixIdentity hFixIdentity hs h0).2.1
    rwa [boxEqTop, matrixIdentity _ (0 : w.A.M.F), matrixEqZero_2, add_zero, matrixEqPow] at this

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
