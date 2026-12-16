module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd2
public import P.LogMeasureWeights.ConePointApproximation.SubringBound
public import P.LogMeasureWeights.ConePointApproximation.RangeBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem zModMemPowIdentity (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (fIff : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → MixedSampleSpace → ZMod (p ^ n)), (∀ v ∈ N, MatrixCondition_2 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (cardEqT p n (powIdentity_7 (fIff v) + subringInProof_20 (fIff v)) C +
            ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 (fIff v) m + ρ (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p - N.card * δ ≤
        submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v => spanRange S n (powIdentity_7 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            spanRange S n (subringInProof_20 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (spanRangeElim S n N' U A C E₁ E₂) := by
  obtain ⟨fMemTop, hBA⟩ := hA.2.1
  choose Bc hBc using fun j => (hcJ j).2.1
  set hZeroGe_8 : ℝ≥0 := ∑ j, Bc j with invFunInProof_6
  have hBLeSubmoduleSystem : ∀ j m μ, subringInProof_20 j m μ ≤ hZeroGe_8 := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := Bc) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (logMeasure p).real Set.univ with mixedEmbeddingInProof_2
  have hValueNonneg_23 : 0 ≤ Λ := measureReal_nonneg
  have hk1Impl : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have hSubMemPow : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1Impl
  set ModelClosedConditionCondition : ℝ := (1 + 4 * n) * (p ^ 2 + fMemTop * p) + (2 * n + 3) * fMemTop * p ^ 2 with invFunInProof_7
  set submoduleSubmonoidEnd : ℝ := n * (hZeroGe_8 * p * Λ + ModelClosedConditionCondition * Λ) with invFunInProof_5
  have hAevalGt_2 : 0 ≤ submoduleSubmonoidEnd := by positivity
  refine ⟨δ / (submoduleSubmonoidEnd + 1), by positivity, fun δ' hValueNonneg_5 hMinEqBy ι _ U hU N hNN' fIff L L' hLF => ?_⟩
  have hErrBound : δ' * submoduleSubmonoidEnd ≤ δ := by
    calc δ' * submoduleSubmonoidEnd ≤ δ / (submoduleSubmonoidEnd + 1) * submoduleSubmonoidEnd := mul_le_mul_of_nonneg_right hMinEqBy hAevalGt_2
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have hφ := measurableConditionRangeFilter hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have hIooIdentity : ∀ μ ∈ windowRange p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have hMeasurableSetEqMeasurableSetIoo : MeasurableSet (windowRange p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding (K := PrimeFieldClosure p) p v) = v := fun v =>
    Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective v
  unfold spanRangeElim
  refine le_trans ?_ ((spanRangeSubmoduleMatrix S hW hN' hE hU.1 hU.2.1 hUI (elimInProof_15 n U A C) hγ hφ).2.2.2
    (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) _)
  set IsAlgebraicCoeffCondition : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with cardInProof_152
  set MulNeZeroMapMulCondition : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    cardEqT p n (powIdentity_7 (fIff v) + subringInProof_20 (fIff v)) (coneInProof_2 q.1 (gam (U q.2))) +
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 (fIff v) q.1)) (gam (U q.2)) +
      ((⨅ μ : U q.2, ρ (fIff v) q.1 μ : ℝ≥0) : ℝ) * weightMass p (gam (U q.2)) * IsAlgebraicCoeffCondition with fIffMeasurePrime
  have hpiece : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (elimInProof_15 n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, MulNeZeroMapMulCondition v q - weightInner p (gam (U q.2)) (gam (U q.2))) ≤
        (elimInProof_15 n U A C q.1 q.2 : ℝ) * submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v => spanRange S n (powIdentity_7 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
              (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            spanRange S n (subringInProof_20 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
              (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (cardGam S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ elimInProof_15 n U A C m i from zero_le) with h0 | injectivePos_2
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold submonoidEnd.TotalDegreeTopCondition
    rw [Finset.sum_map]
    have torsionPoints := cardBound_41 S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ weightInner p (gam (U i)) (gam (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have hMaxEqBy_3 : (cardGam S n N' (U i) m E₁ E₂).ringHomEqSupport ≤ weightInner p (gam (U i)) (gam (U i)) := by
      refine torsionPoints.trans ?_
      nlinarith
    have hvImpl : ∀ v ∈ N, MulNeZeroMapMulCondition v (m, i) ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v)
        (spanRange S n (powIdentity_7 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding (K := PrimeFieldClosure p) p v))))
            (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding (K := PrimeFieldClosure p) p v))) ⊞₂
          spanRange S n (subringInProof_20 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding (K := PrimeFieldClosure p) p v))))
            (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding (K := PrimeFieldClosure p) p v))))
        (cardGam S n N' (U i) m E₁ E₂) := by
      intro v hvImpl
      rw [hinv v]
      obtain ⟨lo, hlo, hUSubsetIcc⟩ := hU.2.2.2.1 i
      refine cardLeMatrix_2 S hW hN' hE (hU.1 i) (hUI i) hlo hValueNonneg_5.le hUSubsetIcc hm
        (Finset.disjoint_left.1 hNN' hvImpl) (hLF v hvImpl) (haJ _) (hcJ _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine continuousInProof_99 _ m μ (hUI i hμ) ?_
        have h1 := elimLeSub (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < elimInProof_15 n U A C m i * μ.toNNReal :=
          mul_pos injectivePos_2 (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases flatAlgebraMap (fIff v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum hvImpl
    simp only [MulNeZeroMapMulCondition] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, cardEqT p n (powIdentity_7 (fIff v) + subringInProof_20 (fIff v)) (rangeFilter_4 n U A C) ≤
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v => spanRange S n (powIdentity_7 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
              (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            spanRange S n (subringInProof_20 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
              (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))
        (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (labSpanRange S n (rangeFilter_4 n U A C) (rangeFilter_4 n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [submonoidEnd.matrixIdentity_49, Finset.sum_map]
    refine Finset.sum_le_sum fun v hvImpl => ?_
    simp only [hinv v]
    have h := rangeLeMatrix_2 S (haJ (fIff v)) (hcJ (fIff v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (hLF v hvImpl)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (powIdentity_7 (fIff v) m ⊓ subringInProof_20 (fIff v) m))
        (ZeroFreeHalfPlane.aevalEqRange p (rangeFilter_4 n U A C m - rangeFilter_4 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [weightInner, ZeroFreeHalfPlane.aevalEqRange]
    linarith
  have hlabel : ∀ v ∈ N,
      cardEqT p n (powIdentity_7 (fIff v) + subringInProof_20 (fIff v)) C +
          ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 (fIff v) m + ρ (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
        cardEqT p n (powIdentity_7 (fIff v) + subringInProof_20 (fIff v)) (rangeFilter_4 n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (elimInProof_15 n U A C q.1 q.2 : ℝ) * MulNeZeroMapMulCondition v q + δ :=
    fun v _ => subringBound_8 hW hA hC hAC hBA hBLeSubmoduleSystem hρ hValueNonneg_5.le hU (fIff v) (haJ (fIff v)) (hcJ (fIff v)) hε0 hSubMemPow hErrBound
  have sqrtLog_7 := rangeBound_18 hW hA hC hAC hU
  have hsum := Finset.sum_le_sum hpiece
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (elimInProof_15 n U A C q.1 q.2 : ℝ) * MulNeZeroMapMulCondition v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (elimInProof_15 n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, MulNeZeroMapMulCondition v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have hlab := Finset.sum_le_sum hlabel
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at hlab
  linarith

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
