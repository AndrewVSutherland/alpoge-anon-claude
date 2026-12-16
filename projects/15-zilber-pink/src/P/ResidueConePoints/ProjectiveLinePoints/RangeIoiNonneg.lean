module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
import P.ResidueConePoints.ProjectiveLinePoints.Isomorphic
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.ResidueConePoints.PrimewiseSpans.InlIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

private theorem rangeIoiNonneg_4 {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {matrixInProof_20 T isLocalHomInProof_8 : ℝ}
    (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (hLogLeT_4 : 1 < isLocalHomInProof_8 → n * Real.log isLocalHomInProof_8 ≤ T) (hT : 0 ≤ T) (hMatrixNonneg_2 : 0 ≤ matrixInProof_20) :
    0 ≤ rangeIoi_9 n b ∧ √(rangeIoi_9 n b) ≤ matrixInProof_20 * T := by
  classical
  have htermImpl : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ rangeIoi_9 n b := by
    unfold rangeIoi_9 rangeIoi
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => htermImpl α m
  refine ⟨hnn, ?_⟩
  have hMulLeT_2 : 0 ≤ matrixInProof_20 * T := mul_nonneg hMatrixNonneg_2 hT
  rw [← Real.sqrt_sq hMulLeT_2]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt isLocalHomInProof_8 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : rangeIoi_9 n b = 0 := by
      unfold rangeIoi_9 rangeIoi
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log isLocalHomInProof_8 := Real.log_nonneg hlo.le
    have hIntegrableOnEqBy : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 isLocalHomInProof_8) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 isLocalHomInProof_8) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => matrixInProof_20 ^ 2 * (Set.Ioo 1 isLocalHomInProof_8).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 hIntegrableOnEqBy).restrict).const_mul _
    have hIoiIdentity : ∫ μ in Set.Ioi (0 : ℝ), matrixInProof_20 ^ 2 * (Set.Ioo 1 isLocalHomInProof_8).indicator (fun x => x⁻¹) μ =
        matrixInProof_20 ^ 2 * Real.log isLocalHomInProof_8 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) isLocalHomInProof_8 ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ matrixInProof_20 ^ 2 * Real.log isLocalHomInProof_8 := by
      intro α m
      rw [← hIoiIdentity]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 isLocalHomInProof_8
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := hMatrixBound_2 α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ matrixInProof_20 ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have hb0Impl : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, hb0Impl]
    have hltImpl : 0 ≤ (n : ℝ) * Real.log isLocalHomInProof_8 := mul_nonneg (Nat.cast_nonneg _) hL
    calc rangeIoi_9 n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, matrixInProof_20 ^ 2 * Real.log isLocalHomInProof_8 := by
          unfold rangeIoi_9 rangeIoi
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (matrixInProof_20 ^ 2 * ((n : ℝ) * Real.log isLocalHomInProof_8)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (matrixInProof_20 ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (hLogLeT_4 hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hltImpl) hT
      _ = (matrixInProof_20 * T) ^ 2 := by ring


private theorem cardLeT (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]
  have h := hI.hcard
  rw [Fintype.card_prod, hG]
  push_cast
  linarith only [h]

theorem rangeIoiNonneg (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D) :
    0 ≤ rangeIoi_9 n b ∧ √(rangeIoi_9 n b) ≤ matrixInProof_20 * T ∧ ∀ v, radius (D.z v) ≤ √(rangeIoi_9 n b) + e₁ := by
  classical
  have hT := hI.hT
  have cardInProof_137 := cardLeT hI
  obtain ⟨P₀, hConj_17, -⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω
    (TotalDegreeRegularCondition.arithmeticInProof_4 ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := rangeIoiNonneg_4 hI.hMatrixBound_2 hI.hsupp cardInProof_137 (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hI.realInProof_4 P₀ hConj_17)) (Nat.cast_nonneg n))
    (hI.hn P₀ hConj_17)) (by linarith only [hT]) (by linarith only [hI.hMatrixBound_4])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have hSubMemPow : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hI.hε]
  obtain ⟨P, errInProof_14, hRes_6, hDepGt_2⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (hI.hlab v) hI.hInjectiveGt) hSubMemPow
  obtain ⟨E, hE⟩ := hI.submoduleZMod_7 P errInProof_14
  have hd := hRes_6 E hE
  have hPrimesEqMemCoe : P ∈ w.submoduleAddSubmonoid := hI.hω errInProof_14
  have hr : radius (w.polynomialIdentity P (D.z v)) = radius (D.z v) := (w.polynomialIdentityIdentity_4 hPrimesEqMemCoe (D.z v)).2
  set X := w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n))) with hX
  have hValuePos_32 : radius X ≤ √(rangeIoi_9 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have hfactImpl : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((cN u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hXIdentity_2
      have hNBound_5 : N.card = k := by
        rw [hXIdentity_2, Finset.card_image_of_injective _ (fun x y h => hDepGt_2 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have hOnePointNotMemN : OnePoint.infty ∉ N := by
        simp [hXIdentity_2]
      have hSupport : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.realInProof_4 P errInProof_14)⟩
      have hij : ((none, lab) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), lab) := by simp
      have hwb := zMODCard (w.sys P h7) b N w.fueterPolyaConjectureStatement (by linarith only [hT]) (hI.hn P errInProof_14) hij cardInProof_137
        hI.hb hI.hMatrixBound_2 hSupport hI.hint hOnePointNotMemN (by rw [hNBound_5]; exact hI.hk) (by rw [hNBound_5]; exact hI.hMatrixBound)
        (by linarith only [hI.hMatrixBound_4]) E (by convert hE.1)
      have h2 := hwb.2.1 (cN v)
      rw [(rangeIoiIdentity w.fueterPolyaConjectureStatement b hI.hb hSupport).1] at h2
      have hXEqCore : X = (w.core P).evalEqZero_2 (coneSubmoduleZMod (w.sys P h7) n b E (none, lab) (some (.inr j), lab) (cN v)) := by
        rw [hX, PairMemDomUpperData.coreIdentity w.derivationInProof P h7]
        rfl
      rw [hXEqCore]
      refine le_of_eq (((w.core P).isometryDistEqEq_2 _ 0).2.trans ?_)
      rw [← h2, Real.sqrt_sq (valueNonneg _)]
    · have h0 : X = 0 := by
        rw [hX]
        unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard
        exact spanEqZero_3 fun α _ => by simp [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, h7]
      rw [h0]
      exact (show radius _ = (0 : ℝ) from dist_self _).le.trans (Real.sqrt_nonneg _)
  calc radius (D.z v) = radius (w.polynomialIdentity P (D.z v)) := hr.symm
    _ ≤ dist (w.polynomialIdentity P (D.z v)) X + radius X := dist_triangle _ _ _
    _ ≤ e₁ + √(rangeIoi_9 n b) := add_le_add hd hValuePos_32
    _ = √(rangeIoi_9 n b) + e₁ := add_comm _ _

end ZeroFreeHalfPlane.Field.QuantitativeImpl
