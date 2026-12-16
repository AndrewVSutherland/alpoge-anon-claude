module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ParameterInequalities.CardNeZero
public import P.GaloisPrimeEstimates.ParameterInequalities.NeZeroLeDivisorsImage
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLeLab2
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLeLab
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.ResidueConePoints.ProjectiveLinePoints.DivisorsImageBound
public import P.ResidueConePoints.ProjectiveLinePoints.DistLeCard
public import P.GaloisPrimeEstimates.ParameterInequalities.PowBound
public import P.GaloisPrimeEstimates.ParameterInequalities.DivisorsImageLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsNeZeroAlgebraicNumbers (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (NeZeroAlgebraicNumbersDivisorsData divisorsImage F) := by
  classical
  obtain ⟨c', hOneBound_45, hL⟩ := neZeroLeDivisorsImage_2 hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g hAddLeFoldl σ₀ σ₁ _ _ _ _ carrierInProof_13 carrierInProof_14 _ _ _ _ N _ AlgebraicNumbersImpl _ divisorsImage F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.subalgebraInProof sc.ω := hAddLeFoldl.2.2.1.subalgebraInProof_10
  have hAlgebraMapLeT : w.algebraMapInProof ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hAddLeFoldl.2.2.2
  obtain ⟨k, hLogHeight_12⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have realInProof_83 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos hT0Impl 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ coefficientNormInProof
    rw [hLogHeight_12]; linarith only [h1, h2, h3]
  obtain ⟨cN, hcinj, hcb⟩ := injectiveBound_2 k F hF
  have hMonoIdentity_3 : w.RpowNonnegCondition c' sc g := PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) hAddLeFoldl
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hAddLeFoldl.1.2.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hY0Impl : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := TotalDegreeRegularCondition.sumEqOne sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.existsComputableEffectiveCase P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let algebraicNumbers_24 : NeZeroAlgebraicNumbersNoneData w sc g c' σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl :=
    { divisorsImage with
      hPowLeAlgebraicNumbers := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 (by omega))
          (by positivity)) (divisorsImage.hPowLeAlgebraicNumbers γ).1, (divisorsImage.hPowLeAlgebraicNumbers γ).2⟩
      hAlgebraicNumbersLeCard := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (Nat.cast_nonneg _))
          divisorsImage.hAlgebraicNumbersLeCard.1, divisorsImage.hAlgebraicNumbersLeCard.2⟩ }
  have hlab := fun v : Fin k => hL w sc g hMonoIdentity_3 hω hAlgebraMapLeT σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl algebraicNumbers_24 k realInProof_83 (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z hzintInProof hzint hzDImpl hzintInProof_8 using hlab
  let D : BinaryForms.Data w.W.M k :=
    { g := fun v => toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [matrixInProof_31, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply hcinj
        simp [matrixInProof_31] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => divisorsImage.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = divisorsImage.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := CeilLtAddOneHcTheory.divisorsImageBound_4 hOneBound_45 le_rfl hAddLeFoldl divisorsImage hLogHeight_12 cN hcinj
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR hzintInProof hzDImpl hzintInProof_8
  obtain ⟨hnz, hnfImpl, torsionPoints, hfl, hsq, hErrBound⟩ := CeilLtAddOneHcTheory.distLeCard_9 hOneBound_45 le_rfl hAddLeFoldl divisorsImage hLogHeight_12 hI
  have hneg := CeilLtAddOneHcTheory.topLeRangeIoi hOneBound_45 le_rfl hAddLeFoldl divisorsImage hLogHeight_12 hI
  have spanUniv_33 := CeilLtAddOneHcTheory.powBoundInProof_256 hOneBound_45 le_rfl hAddLeFoldl divisorsImage hLogHeight_12 hI
  have hfp := CeilLtAddOneHcTheory.divisorsImageBound_3 hOneBound_45 le_rfl hAddLeFoldl divisorsImage hLogHeight_12 hI
  have hfi := CeilLtAddOneHcTheory.divisorsImageLePow_2 hOneBound_45 le_rfl hAddLeFoldl divisorsImage hLogHeight_12 hI
  have he0 := sc.valuePos
  have hPowEqOneLePow_62 : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ coefficientNormInProof
  have hPowIdentity_363 : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    hAddLeFoldl.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have he1 : sc.e ≤ 1 := hPowIdentity_363.trans (inv_le_one_of_one_le₀ hPowEqOneLePow_62)
  have hLe_54 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.hPowBound_2.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.valuePos_2]
  have hPowEqBy_157 : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := hLogHeight_12
    cN := cN
    injectiveInProof_63 := hcinj
    hAddBound := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    hFNotMem := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    valueNonneg_13 := by positivity
    logLeMax := le_rfl
    hPowLeDivisorsImage := hnz
    normEqProdCexp := hnfImpl
    curBound := torsionPoints
    cardBound_7 := hfl
    hSqrtLePow := hsq
    neg := hneg
    hLogLePow_2 := by
      intro u hu logNumberField_3 t ht1Impl ht Θ _ _ hΘ Z hZImpl κ hκ A₀ hMvPolynomialLeMax hA
      obtain ⟨y, hy1, hy2, hy3Impl⟩ := matrixLeLab hI h3 u hu logNumberField_3 ht1Impl ht Z hZImpl hΘ κ (hκ.trans hPowEqBy_157) A₀ hMvPolynomialLeMax
        (fun γ hγ o o' h => congrArg (lieLeNorm (w.linearIndependentMemSubmodule 1)) (hA γ hγ o o' h))
      have hG : divisorsImage.singleIdentityLeD t A₀ = rangeIoiInr sc.n divisorsImage.b divisorsImage.j divisorsImage.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show matrixInProof_92 sc g = matrixInProof_105 (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hErrBound]⟩
    hTLePow := by
      intro t ht1Impl ht Θ _ _ hΘ Z hZImpl κ hκ A₀ hMvPolynomialLeMax hA
      obtain ⟨y, hy1, hy2, hy3Impl⟩ := matrixLeLab_2 hI h3 ht1Impl ht Z hZImpl hΘ κ (hκ.trans hPowEqBy_157) A₀ hMvPolynomialLeMax
        (fun γ hγ o o' h => congrArg (lieLeNorm (w.linearIndependentMemSubmodule 1)) (hA γ hγ o o' h))
      have hG : divisorsImage.singleIdentityLeD t A₀ = rangeIoiInr sc.n divisorsImage.b divisorsImage.j divisorsImage.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show matrixInProof_92 sc g = matrixInProof_105 (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hErrBound]⟩
    hLogLePow_3 := hfp
    errInProof := hfi
    mean := spanUniv_33 }⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
