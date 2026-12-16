module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsOnePointZMod
public import P.ResidueBoxProfiles.RampProfileBounds.RangeIdentityBound2
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ConeRevSpan
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ZModGt
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem matrixConditionBound : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, IsUniformLocal E → IsPolarToInvariants (u₀ E) ∧ IsFixedByStabilizer E (u₀ E) ∧
          dist (coreInProof_34 h η β r k₀ w sc.n i P E) (u₀ E) ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
  obtain ⟨c₁, h₁⟩ := HNcardDvdAbsTheory.existsOnePointZMod_3
  obtain ⟨c₂, h₂⟩ := HPosEnvTheory.rangeIdentityBound
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc hquotInProof_2 invLeInv P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, hNBound_5, hℓ, hB, hSLeUniv⟩ :=
    h₁ hquotInProof_2 (ParWidthFactorialBoundTestData.mono (le_max_left _ _) invLeInv) P hP i
  have hErrBound := h₂ hquotInProof_2 (ParWidthFactorialBoundTestData.mono (le_max_right _ _) invLeInv) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := ArtinLSeries.IndicatorProfiles.zModBound_22 (w.sys P h7) w.fueterPolyaConjectureStatement hn h7 hrp L hNBound_5 ℓ hℓ hB s
  have hT := ArtinLSeries.IndicatorProfiles.zModGt_69 (w.sys P h7) w.fueterPolyaConjectureStatement hn h7 hrp L hB s u
  let eRImpl : (Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (artinLSeriesCutOutInWeight β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ with ht
  refine ⟨fun E => t • ArtinLSeries.IndicatorProfiles.coneRevSpan (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (ResidueGeometry.uniqueApplySymmApply eRImpl) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have hEImpl : IsUniformLocal fun o l => E o ((), l) := IsUniformLocal.comp hE (ResidueGeometry.uniqueApplySymmApply eRImpl)
    obtain ⟨hIn, memStabilizerIff⟩ := hT.1 _ hEImpl
    have hF : IsFixedByStabilizer E (ArtinLSeries.IndicatorProfiles.coneRevSpan (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      IsFixedByStabilizer.mono memStabilizerIff fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [hSLeUniv E hE, RadialMetricAction.distIdentity]
      have hd : dist (ArtinLSeries.IndicatorProfiles.coneRevIdealInclusion (w.sys P h7) L (artinLSeriesCutOutInWeight β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (ArtinLSeries.IndicatorProfiles.coneRevSpan (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (ArtinLSeries.IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) := by
        have h2 := hu _ hEImpl
        rw [OnePointMeasurableRealToNNRealTheory.valueEqZero_38, boxEqTop] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (ArtinLSeries.IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ ResidueFamilyEstimates.oneInProof sc 1 := hErrBound

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
