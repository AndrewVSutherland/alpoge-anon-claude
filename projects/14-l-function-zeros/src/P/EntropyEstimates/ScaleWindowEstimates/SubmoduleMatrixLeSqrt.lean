module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.HB'XBTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0

variable (A : ArithmeticGaussianGeometry) {Γ Δ Θ carrierInProof : Type}

private theorem matrixEqZero_145 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.firstMoment = 0) (hfix : IsFixedByStabilizer Z y) : conePairing y (entropyFiltration A.toGaussianGeometry Z') = 0 := by
  have inlInr : IsPolarToInvariants (0 : A.M.F) := fun p _ => by simp
  have h' := (distIdentity_2 h (matrixCondition_2 hy) inlInr (by rw [boxEqTop]; exact matrixCondition_2 hy) hfix (submoduleMatrixIsClosed Z).1.zero
    (submoduleMatrixIsClosed Z').1.zero (submoduleMatrix_3 (W := A.toGaussianGeometry) hZ')).2.1
  rw [boxEqTop, xIdentity, matrixEqZero, matrixEqZero_2, add_zero] at h'
  exact h'

theorem submoduleMatrixLeSqrt {X₀ : MixedSampleSpace → Γ} {D : MixedSampleSpace → Δ} {B' : MixedSampleSpace → Θ} {B'' : MixedSampleSpace → carrierInProof}
    (hValuationIdentity_3 : Loc X₀) (hD : Loc D) (hB' : Loc B') (locB : Loc B'')
    (hi₁ : Indep (pairVariables X₀ D) B') (hi₂ : Indep X₀ (pairVariables B'' D))
    (hf₁ : IsDeterminedBy (pairVariables B'' X₀) (pairVariables B' X₀)) (hf₂ : IsDeterminedBy (pairVariables B' X₀) (pairVariables B'' X₀))
    {H₀ : ℝ} (memSpanPair : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.firstMoment = 0) (hxNImpl : IsPolarToInvariants x) (hx : IsFixedByStabilizer (pairVariables X₀ D) x)
    (hf₀ : f.firstMoment = 0) (hf : IsFixedByStabilizer (pairVariables B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (heImpl : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ entropyFiltration A.toGaussianGeometry B') (f ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤ e₁)
    (hfB : conePairing f (entropyFiltration A.toGaussianGeometry B'') ≤ e') :
    ∀ u : A.M.F, u.firstMoment = 0 → IsFixedByStabilizer X₀ u →
      conePairing x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * radius u := by
  intro u minimalPeriodInProof hu
  have hMulNonnegIdentity_17 : 0 ≤ H₀ := le_trans (valueNonneg_20 X₀) memSpanPair
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (pairVariables X₀ D) := AbsSubLeExpectEqSumDivCardTheory.locGt hValuationIdentity_3 hD Prod.mk
  have hIndepIdentity_141 : Indep X₀ B' := Indep.mono hi₁ (submoduleInjective X₀ D) (submoduleInjectiveSubmodule B')
  have hIndepIdentity_46 : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (submoduleInjective B'' D) (submoduleInjectiveSubmodule X₀)
  have hB'X : Indep B' X₀ := Indep.symm hIndepIdentity_141
  have hIndepIdentity_164 : Indep (pairVariables (pairVariables X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h ⊢; tauto) (submoduleInjectiveSubmodule B')
  have inlInr : IsPolarToInvariants (0 : A.M.F) := fun p _ => by simp
  have hPN : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry X₀) := matrixCondition hValuationIdentity_3
  have hMatrixConditionIdentity_28 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry B'') := matrixCondition locB
  have hSubmoduleMatrixEqFam : IsFixedByStabilizer (pairVariables X₀ D) (entropyFiltration A.toGaussianGeometry X₀) := IsFixedByStabilizer.mono (submoduleMatrix_3 hValuationIdentity_3) (submoduleInjective X₀ D)
  have hSubmoduleMatrixIdentity_61 : IsFixedByStabilizer (pairVariables B'' D) (entropyFiltration A.toGaussianGeometry B'') := IsFixedByStabilizer.mono (submoduleMatrix_3 locB) (submoduleInjective B'' D)
  have hfN : IsPolarToInvariants f := matrixCondition_2 hf₀
  have hMatrixConditionIdentity_22 : IsPolarToInvariants (f ⊞₂ entropyFiltration A.toGaussianGeometry B'') := matrixCondition_2 (by rw [L2Filtration.addIdentity, hf₀, hMatrixConditionIdentity_28.eNNRealLeBall, add_zero])
  have hMatrixConditionIdentity_53 : IsPolarToInvariants (x ⊞₂ entropyFiltration A.toGaussianGeometry X₀) := matrixCondition_2 (by rw [L2Filtration.addIdentity, hxNImpl.eNNRealLeBall, hPN.eNNRealLeBall, add_zero])
  have hfP : conePairing f (entropyFiltration A.toGaussianGeometry X₀) = 0 := matrixEqZero_145 A (Indep.symm hi₂) hValuationIdentity_3 hf₀ hf
  have hFeqImpl : entropyFiltration A.toGaussianGeometry (pairVariables B' X₀) = entropyFiltration A.toGaussianGeometry B'' ⊞₂ entropyFiltration A.toGaussianGeometry X₀ := by
    rw [leAntisymmSetoidBoundEq (W := A.toGaussianGeometry) hf₂ hf₁]; exact (entropyFiltration_pair_and_orthogonal_of_indep hIndepIdentity_46).1
  have hswap : entropyFiltration A.toGaussianGeometry (pairVariables X₀ B') = entropyFiltration A.toGaussianGeometry (pairVariables B' X₀) :=
    leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h ⊢; tauto)
  have hDistIdentityIdentity_8 := distIdentity_2 (Indep.symm hi₂) hfN hMatrixConditionIdentity_28 hMatrixConditionIdentity_22 hf hSubmoduleMatrixIdentity_61 (submoduleMatrixIsClosed X₀).1.zero
    (submoduleMatrix_3 (W := A.toGaussianGeometry) hValuationIdentity_3)
  have pairInProof_27 : conePairing f (entropyFiltration A.toGaussianGeometry (pairVariables X₀ B')) ≤ e' := by
    rw [hswap, hFeqImpl]
    have h := hDistIdentityIdentity_8.2.1
    rw [boxEqTop, matrixEqZero_2, add_zero] at h
    rw [h]; exact hfB
  have hlowImpl : 0 ≤ conePairing f (entropyFiltration A.toGaussianGeometry X₀) + e' := by rw [hfP]; linarith
  have hbrImpl := matrixLeSqrt A.toGaussianGeometry hValuationIdentity_3 hB' hXD hIndepIdentity_141 hIndepIdentity_164 hf₀ hxNImpl hx hΛ heImpl memSpanPair hH₁
    ((dist_comm _ _).trans_le hd) pairInProof_27 hlowImpl
  have hDistIdentityIdentity_12 := distIdentity_2 hi₁ hxNImpl hPN hMatrixConditionIdentity_53 hx hSubmoduleMatrixEqFam (submoduleMatrix_3 (W := A.toGaussianGeometry) hB') (submoduleMatrixIsClosed B').1.zero
  have hyP : conePairing (x ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀) = conePairing x (entropyFiltration A.toGaussianGeometry X₀) := by
    have h := hDistIdentityIdentity_12.2.1
    rw [boxEqTop, matrixEqZero, add_zero] at h
    exact h
  have hnPImpl : radius (entropyFiltration A.toGaussianGeometry X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [radius_sq_entropyFiltration_eq_entropy hValuationIdentity_3]; exact memSpanPair))
  have hgPImpl : conePairing (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := matrixLeDist (entropyFiltration A.toGaussianGeometry X₀) (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (x ⊞₂ entropyFiltration A.toGaussianGeometry B')
    have h2 : radius (entropyFiltration A.toGaussianGeometry X₀) * dist (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (x ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul hnPImpl ((dist_comm _ _).trans_le hd) dist_nonneg hSqrtEqMulNonneg
    have c1 := matrixIdentity (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀)
    have c2 := matrixIdentity (x ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀)
    linarith
  have hassoc : f ⊞₂ (entropyFiltration A.toGaussianGeometry B'' ⊞₂ entropyFiltration A.toGaussianGeometry X₀) = (f ⊞₂ entropyFiltration A.toGaussianGeometry B'') ⊞₂ entropyFiltration A.toGaussianGeometry X₀ := by
    have h := hDistIdentityIdentity_8.2.2
    rw [boxEqTop, xIdentity] at h
    exact h
  have hHB'XIdentity := SqrtSqBTheory.distLeMatrix_14 A hB'X f
  rw [hFeqImpl, hassoc, hfP] at hHB'XIdentity
  have hDistLeLam : dist ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ((f ⊞₂ entropyFiltration A.toGaussianGeometry B'') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ((f ⊞₂ entropyFiltration A.toGaussianGeometry B'') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hDistLeLam)
  have hAlgebraMapEqUniv := distIdentity_2 (Indep.symm hi₂) hMatrixConditionIdentity_22 inlInr (by rw [boxEqTop]; exact hMatrixConditionIdentity_22)
    ((submoduleMatrixIsClosed (pairVariables B'' D)).1.box _ hf _ hSubmoduleMatrixIdentity_61) (submoduleMatrixIsClosed (pairVariables B'' D)).1.zero
    (submoduleMatrix_3 (W := A.toGaussianGeometry) hValuationIdentity_3) hu
  have hfu : conePairing ((f ⊞₂ entropyFiltration A.toGaussianGeometry B'') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) u = conePairing (entropyFiltration A.toGaussianGeometry X₀) u := by
    have h := hAlgebraMapEqUniv.2.1
    rw [xIdentity, matrixEqZero, zero_add] at h
    exact h
  have hIdealIdentityNotMem : conePairing u (entropyFiltration A.toGaussianGeometry B') = 0 := matrixEqZero_145 A hIndepIdentity_141 hB' minimalPeriodInProof hu
  have c1 := matrixBound u x (entropyFiltration A.toGaussianGeometry B')
  have c2 := matrixBound u (x ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀)
  have c3Impl := matrixLeDist u ((x ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀)
  have hDistEqBy : dist ((x ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ≤ e₁ := by
    have h := distBound (x ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀) (f ⊞₂ entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry X₀)
    rw [dist_self, add_zero] at h
    linarith
  have ofNatCond := matrixLeDist u ((f ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) ((f ⊞₂ entropyFiltration A.toGaussianGeometry B'') ⊞₂ entropyFiltration A.toGaussianGeometry X₀)
  have hnuImpl := valueNonneg u
  have ofNatCond_2 := mul_le_mul_of_nonneg_left hDistEqBy hnuImpl
  have dvdRflAlg := mul_le_mul_of_nonneg_left hdist hnuImpl
  have dvdRflMk := matrixIdentity x u
  have htFinrankBound := matrixIdentity ((f ⊞₂ entropyFiltration A.toGaussianGeometry B'') ⊞₂ entropyFiltration A.toGaussianGeometry X₀) u
  have mkHu := matrixIdentity (entropyFiltration A.toGaussianGeometry X₀) u
  rw [add_mul]
  linarith

end ArtinLSeries.MatrixDimDimData.HB'XBTheory
