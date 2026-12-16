module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataNeZero
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.RangeLeIdealInclusion
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IdealInclusionBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrtLeMul (E : LocalResolutionData L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hPowEqPowAdd : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 hPowEqPowAdd.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.hValuePos.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem sumMemRange_7 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomialSubringCondition L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : MixedSampleSpace → expIdentity E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.NLeMDepthLeDisjointNLeMData f n m F Λ → f a τ i ≠ 0 →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.localResolutionData_2 * ∑ j ∈ Finset.range (f a τ i), E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i)) (E.artinLSeriesLocalResolutionData_6 i) j -
          (Real.sqrt E.N₁)⁻¹ * radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q X) *
            radius (E.icoInProof (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q X)
          (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := NLeMDepthLeTheory.rangeLeIdealInclusion hH (k + 2)
  obtain ⟨c₂, h₂⟩ := localResolutionDataNeZero hH (k + 2)
  obtain ⟨c₃, h₃⟩ := NLeMDepthLeTheory.idealInclusionBound_6 hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI hfaImpl hAdm hPosIdentity hTopIdentity_3 hX => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hAddIdentity_132 : i + E.m₁ < E.intermediateFieldAlgebraicClosure := hI.hAddStrictBound a τ i hfaImpl
  have hILeK : i < E.intermediateFieldAlgebraicClosure := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hILeK⟩
  have hV : E.logInProof_8 (τ, i) ∈ E.kernelInProof := by
    unfold kernelInProof
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, artinLSeriesLocalResolutionData_3 f τ' j ≠ 0 → j + E.m₁ < E.intermediateFieldAlgebraicClosure := by
    intro τ' j h
    unfold artinLSeriesLocalResolutionData_3 at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.hAddStrictBound b τ' j hb
  have hPdimT : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ hZ1 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have hFMemIntermediateField : f a τ i ≤ F := by
    calc f a τ i ≤ artinLSeriesLocalResolutionData_3 f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.univRange (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i)) := by
          unfold univRange
          have hm2Impl : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.logInProof_8 x = E.logInProof_8 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => artinLSeriesLocalResolutionData_3 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) hm2Impl
      _ ≤ F := hI.flatLeM _
  have hm1 : 1 ≤ m := hI.nBound.trans hI.n_le_m
  have e₁ := h₁ E hCoeffMemExpBound f n m F Λ q X a τ i hI hfaImpl hAdm hPosIdentity hTopIdentity_3 hX
  have e₂ := h₂ E monicInProof_35 m F q (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) τ i (f a τ i) X hm1 hI.hFLeM
    hI.realInProof_10 hI.natAbsLeSubgroup (E.antitoneBound (artinLSeriesLocalResolutionData_3 f) hV).1
    (fun j => (E.mulBoundInProof_46 hI hV j).trans hI.hMulBound_17)
    (fun j hj => E.valueEqZero_299 (artinLSeriesLocalResolutionData_3 f) hV ((hI.flatLeM _).trans hj))
    (fun j _ => (E.addLeSub_2 (artinLSeriesLocalResolutionData_3 f) hf hPdimT hV j).1)
    (fun j => (E.addLeSub_2 (artinLSeriesLocalResolutionData_3 f) hf hPdimT hV j).2) hAddIdentity_132 hFMemIntermediateField hAdm hPosIdentity hTopIdentity_3 hX
  have e₃ := h₃ E hMonoIdentity f n m F Λ q X a τ i hI hfaImpl hAdm hPosIdentity hTopIdentity_3 hX
  have e₄ := sqrtLeMul E k
  linarith

end ArtinLSeries.LocalResolutionData

end
