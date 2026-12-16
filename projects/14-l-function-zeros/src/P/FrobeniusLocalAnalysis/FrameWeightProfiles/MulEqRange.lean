module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.RangeIndicator
public import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L)

theorem mulEqRange (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * rangeIoi_6 m (E.coneAckMembershipNe (E.logToNNReal σ F)) = ∑ V ∈ E.kernelInProof, E.localResolutionData_2 * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.framePre j, (E.g.tendstoGtElimDistinct t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.framePre_2 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.framePre j, μ ∈ E.g.tendstoGtElimDistinct t := by
        simpa [framePre_2] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (TendstoFinsetSumCondition.disjointInProof_2 _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [framePre_2, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.framePre j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.hLe_11
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [framePre, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have hEvalEqMapZero : ∀ j, IntegrableOn (fun μ : ℝ => (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ToAlgEquivApplyToLinearEquivApplyTheory.integrableOnIndicator E.g t
  have hpiece : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.framePre_2 j).indicator (1 : ℝ → ℝ) μ / μ = E.localResolutionData_2 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ToAlgEquivApplyToLinearEquivApplyTheory.integrableOnIndicator E.g t]
    simp_rw [ToAlgEquivApplyToLinearEquivApplyTheory.ioiIndicator]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, localResolutionData_2]
  have hMulBound_31 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) * E.localResolutionData_2 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.coneAckMembershipNe (E.logToNNReal σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (E.logToNNReal σ F τ j k : ℝ) * ((E.framePre_2 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [coneAckMembershipNe, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ToAlgEquivApplyToLinearEquivApplyTheory.indicatorInProof_3, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (hEvalEqMapZero j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hpiece]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.logToNNReal σ F τ j k : ℝ) =
      if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold logToNNReal
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h1Impl := h1 (τ, j) k
        rw [hA] at h1Impl ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.intermediateFieldAlgebraicClosure →
      E.logInProof_8 (E.logInProof_8 x) = E.logInProof_8 x ∧ (E.logInProof_8 x).2 < E.intermediateFieldAlgebraicClosure := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.hOneBound_2
    have h1 := Nat.mod_add_div (E.intermediateFieldAlgebraicClosure - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have hk0Impl : (E.intermediateFieldAlgebraicClosure - 1 - (j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁) * τ'),
          j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁ + (E.intermediateFieldAlgebraicClosure - 1 - (j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁) * τ', j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁)
      rw [hk0Impl, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁ < E.intermediateFieldAlgebraicClosure
      simp only at hj'
      omega
  have hILtBase : E.kernelInProof = (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = x) := by
    ext x
    simp only [kernelInProof, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold rangeIoi_6 rangeIoi_2
  simp_rw [hMulBound_31]
  rw [hILtBase, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 hj
  by_cases ht : E.logInProof_8 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end ArtinLSeries.LocalResolutionData

end
