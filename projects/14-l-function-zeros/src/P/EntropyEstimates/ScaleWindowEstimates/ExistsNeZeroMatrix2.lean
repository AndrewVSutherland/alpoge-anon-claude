module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.ExpMulPos
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SpanLeCard
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.PowRpowInvNatCastRLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem existsNeZeroMatrix_9 : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ X : MixedSampleSpace → CoeffEvalCondition 𝓔 N, IsUniformLocal X →
      radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hExpBound_12 : Θ ^ 5000 ≤ sc.T := hS.hPowBound_7
  have hT0Impl : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) hExpBound_12
  have ht0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl _
  have idealMembershipAddBound : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans hExpBound_12) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.hMLeR
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.realInProof_6 (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have differentiableOnEqExp : Real.log (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q)) ≤
      Fintype.card (matrixInProof_2 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [AffineHeightSubfieldCondition, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : matrixInProof_2 κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (matrixInProof_2 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q, IsUniformLocal (pairVariables C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := FamImpl.projIdentity_3 (FamilyOperations.distDistBound 1 Prod.fst
      (FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun
        (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))) C X hCX
    unfold arithmeticSearchHeights
    rw [e]
    have hB : IsUniformLocal fun o => zMod_19 (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      FamilyOperations.comapGt zModToFun (pairVariables C X) hCX
    have hpi := RpowLeRpowRLeTheory.famProductSubmodules_2 hE.subfieldIdentity_2 hS J _ hB
    have hCuImpl : IsUniformLocal C := (indepIff.1 hCX).1
    have hF := SumMapLeLogIffExpLeTheory.powLeLog_12 w.A.toGaussianGeometry hCuImpl (Z := C) (fun _ _ h => h)
    have hMap_2 : radius (entropyFiltration w.A.toGaussianGeometry C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [valueNonneg (entropyFiltration w.A.toGaussianGeometry C)]
    have hDivisorsImageDistinct_2 : ∀ u : w.A.M.F, radius (projFixedByStabilizer X u) ≤ radius u := by
      intro u
      have h := ShareDistSmulTheory.distBound_12 (W := w.A.toGaussianGeometry) X u 0
      rw [InjInjectivePadicValNatData.vIdentity_5 (FamilyOperations.submoduleMatrix_41 X)] at h
      unfold radius
      exact h
    refine (hDivisorsImageDistinct_2 _).trans ((ResidueFamilyEstimates.InvLeInvMulLtMulTheory.spanLeCard _ _).trans ?_)
    rw [valuationIdentity_3, NNReal.coe_one, one_mul]
    have hDistGtFam : radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_19 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_19 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      radius (entropyFiltration w.A.toGaussianGeometry C) ≤ _
    linarith
  · unfold arithmeticSearchHeights
    show radius (FamImpl.submoduleInProof_179 _ X) ≤ _
    rw [FamImpl.submoduleInProof_179, dif_neg hC]
    simpa using ht0Impl

end ArtinLSeries.Filter.PowRpowInvNatCastRLeTheory

end
