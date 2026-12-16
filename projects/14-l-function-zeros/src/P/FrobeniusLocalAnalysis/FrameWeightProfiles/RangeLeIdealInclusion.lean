module
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.StepBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NLeMDepthLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rangeLeIdealInclusion (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomialSubringCondition L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : MixedSampleSpace → expIdentity E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.NLeMDepthLeDisjointNLeMData f n m F Λ → f a τ i ≠ 0 →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.localResolutionData_2 * ∑ j ∈ Finset.range (f a τ i), E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i)) (E.artinLSeriesLocalResolutionData_6 i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i (f a τ i))) q X)
          (E.S.isUnitIffEval (E.icoInProof (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := stepBoundInProof_2 hH k
  obtain ⟨c₂, h₂⟩ := localResolutionDataSubring hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI hfaImpl hAdm hPosIdentity hTopIdentity_3 hX => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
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
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ hZ1 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have hsingle : f a τ i ≤ artinLSeriesLocalResolutionData_3 f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have hFMemIntermediateField : f a τ i ≤ F := by
    calc f a τ i ≤ artinLSeriesLocalResolutionData_3 f τ i := hsingle
      _ ≤ E.univRange (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i)) := by
          unfold univRange
          have hm2Impl : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.logInProof_8 x = E.logInProof_8 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => artinLSeriesLocalResolutionData_3 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) hm2Impl
      _ ≤ F := hI.flatLeM _
  have hMeasurableConstIdentity : 1 ≤ m := le_trans hI.nBound hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.logIdentity_59 (τ, i) hILeK
  set d := f a τ i with hd
  set V := E.logInProof_8 (τ, i) with hVdef
  let v : PrimesResLargeErrData L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have hMulBound_31 : E.coneAckMembershipNe v = E.idealInclusion (artinLSeriesLocalResolutionData τ i d) := by
    funext τ' k μ
    unfold coneAckMembershipNe idealInclusion artinLSeriesLocalResolutionData
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have hpmImpl : ∀ τ' j, artinLSeriesLocalResolutionData τ i d τ' j ≤ m := by
    intro τ' j
    unfold artinLSeriesLocalResolutionData
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, artinLSeriesLocalResolutionData τ i d τ' j ≤ artinLSeriesLocalResolutionData_3 f τ' j := by
    intro τ' j
    unfold artinLSeriesLocalResolutionData
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact hsingle
    · exact Nat.zero_le _
  have elimSym_2 : E.MatrixPosCardBitsData m (E.coneAckMembershipNe v) q := by
    rw [hMulBound_31]; exact E.idealInclusion_3 _ hpmImpl hMeasurableConstIdentity hI.natAbsLeSubgroup hI.realInProof_10 hAdm
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have logHeightInProof_10 : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.hFLeM
    calc (F : ℝ) ≤ E.Z := this.trans hI.realInProof_10
      _ ≤ E.Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have flagInProof : E.NeZeroSubmoduleCondition m F (E.Z ^ k')⁻¹ (E.coneAckMembershipNe v) :=
    h₂ E monicInProof_35 m F v (artinLSeriesLocalResolutionData τ i d) hMeasurableConstIdentity hI.realInProof_10 hI.natAbsLeSubgroup logHeightInProof_10 hpmImpl elimSym_2.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun hMulBound_31 τ') j) μ)) (fun V' => (E.unfoldSumLeSumLe_2 hpc V').trans (hI.flatLeM V'))
  obtain ⟨hanti, -⟩ := E.antitoneBound (artinLSeriesLocalResolutionData_3 f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.hValuePos.le (le_trans (by norm_num) hZ1))
  have hBBound_11 : ∀ j, E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j ≤ E.g.β * E.Z := fun j =>
    (E.mulBoundInProof_46 hI hV j).trans (hA ▸ hI.hMulBound_17)
  have algebraMapInProof_146 : ∀ j, F ≤ j → E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j = 0 := fun j hj =>
    E.valueEqZero_299 (artinLSeriesLocalResolutionData_3 f) hV ((hI.flatLeM V).trans hj)
  have hfkImpl : E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i) ≠ 0 := by
    unfold artinLSeriesLocalResolutionData_9
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hfaImpl) hsingle)
  obtain ⟨hByIdentity_139, hα0, hAddIdentityHPdimT⟩ := E.addIdentity_373 (artinLSeriesLocalResolutionData_3 f) hf hPdimT hV hnum hfkImpl
  rw [hpo] at hAddIdentityHPdimT
  have hc := h₁ E hCoeffMemExpBound m m F q (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V) (E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i)) τ i v X hMeasurableConstIdentity
    le_rfl hI.hFLeM hI.realInProof_10 hI.natAbsLeSubgroup hILeK hanti hBBound_11 algebraMapInProof_146
    (fun j hj => hα0 j ((hI.flatLeM V).trans hj)) hByIdentity_139 hAddIdentityHPdimT elimSym_2 flagInProof (E.oneLeIffNeZeroNeZero hPosIdentity) hTopIdentity_3 hX
  have hsum : ∑ j ∈ Finset.range F, E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ hFMemIntermediateField]
    have e1 : ∑ j ∈ Finset.range d, E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.localStarCondition_2 (artinLSeriesLocalResolutionData_3 f) V (E.artinLSeriesLocalResolutionData_6 i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, hMulBound_31] at hc
  exact hc

end ArtinLSeries.LocalResolutionData.NLeMDepthLeTheory

end
