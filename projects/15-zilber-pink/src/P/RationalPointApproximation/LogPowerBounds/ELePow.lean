module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.ResidueConePoints.DigitShiftInvariance.DistBound
public import P.RationalPointApproximation.LogPowerBounds.LogLePow2
public import P.RationalPointApproximation.LogPowerBounds.LogLePow
public import P.RationalPointApproximation.LogPowerBounds.KLeLog
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist
public import P.RationalPointApproximation.LogPowerBounds.DistLeMatrix
public import P.RationalPointApproximation.RationalPointSteps.AddGtSupportMonomial
public import P.RationalPointApproximation.LogPowerBounds.AlgebraMapLePow
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.DataCast
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LocEqExpIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AddBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ImageSubset
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

set_option maxHeartbeats 800000 in
theorem eLePow (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : MixedSampleSpace → expIdentity w.D q₀) (Y : MixedSampleSpace → expIdentity w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Ls ^ c ≤ S → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ Ls ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    IsUniformLocal (pairVariables X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * Ls ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), w.DigitsCondition P 1 (rankLeMinpoly S) E (w.submoduleInProof_5 β X) →
      dist (w.polynomialIdentity P y) (w.derivationInProof.indicatorIdentity P (fun μ => f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), IsUniformLocal (pairVariables E E₀) ∧
      ∀ v : ℕ, v < k → w.DigitsCondition P 1 (rankLeMinpoly S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => -(v : 𝓞 L) * w.submoduleInProof_5 β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * Ls ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.EvalGtNcardCondition (S ^ 9)⁻¹ fun P => ∀ E E₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), IsUniformLocal (pairVariables E E₀) →
        (∀ v : ℕ, v < k → w.DigitsCondition P 1 (rankLeMinpoly S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X fun o => -(v : 𝓞 L) * w.submoduleInProof_5 β Y o))) →
        dist (w.polynomialIdentity P u) (w.derivationInProof.indicatorIdentity P (fun μ => measurableNNReal k f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E) ⊞₂
          w.derivationInProof.indicatorIdentity P (fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G Ls l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hAlgebraMapLeT hL2 hLc hLogBound_40 hLogLeS hLogEqLogNonneg_11 hl2Impl hfm hfl hfμ hfsImpl hPl
    hk3 hKStrictBound hQ1Impl hLogLePow_12 hB he hXY hy hR₀ hf₀ hzintInProof_3 hzintInProof_2 pairInProof_27
  have hPlace : ZeroFreeHalfPlane.UltrafilterFilterAtTopUniformOnData ω S G := hreg.1
  have hω : w.subalgebraInProof ω := hreg.2.1
  have hS : 100 ≤ S := hPlace.1
  have hSLeSubmoduleCompletion : S ^ 50 ≤ G := hPlace.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hPlace.2.2.2
  have hAlgebraMapLeS : w.algebraMapInProof ^ 10 ≤ S := hreg.2.2
  have hPowEqLeTrans_70 : Ls ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hNeInProof : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hl1Impl : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hLogEqLogNonneg_11
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hLogLeL_2 : Real.log l ≤ Ls := by
    have h1 := hPl P₀ hP₀
    have h2 := hLogLeS P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log hAlgebraMapNeZero h3
    linarith
  have hk1Impl : 1 ≤ k := by omega
  have hValueEqZero_15 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1Impl
  obtain ⟨z, N, hzintInProof, hzint, hN, hInlBoundBGt, hzDImpl, distMvPolynomial⟩ := supportMonomialLeDist_2 w hy hl1Impl
  set R : ℕ := N + 1 with hSubmoduleConditionEqMaxSubmodule
  have hLogLeR_2 : BinaryForms.IsIntegerStepWithin z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [hSubmoduleConditionEqMaxSubmodule]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [hSubmoduleConditionEqMaxSubmodule]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [hSubmoduleConditionEqMaxSubmodule]
  have factorialInProof_189 : (R : ℝ) ≤ 100 * l * Ls ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [hSubmoduleConditionEqMaxSubmodule]
    nlinarith
  choose g hSubmoduleSubfieldIdentity_2 hMulMemDep using fun v : Fin k => locEqExpIdentity (w.linearIndependentMemSubmodule β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.RangeStepCondition (g v • z) := fun v => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact w.isRatInProof_3 _ hzintInProof
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (g v • z) R := fun v => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot hLogLeR_2 _
  obtain ⟨E, hEqInProof_43, naturalInProof_39, hAlgebraMapMembership, hH⟩ : ∃ E : w.SupportMonomialDataMatrixExtData k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨CastInjNegInjTheory.dataCast_2 w hk1Impl (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have hCardLeR : (E.sumR : ℝ) = k * R := by
    simp [BinaryForms.Data.sumR, hAlgebraMapMembership]
  have hDz : ∀ v, w.heightImpl (E.z v) = w.heightImpl z := fun v => by
    rw [hEqInProof_43, GaussianGeometry.arithmeticActionLeftMulMatrix, w.heightIdentity_2 _ hzintInProof]
  set B' : ℝ := max B 0 with hLogHeight_13
  have hMulNonneg_3 : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have hMulEqMaxLe : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with hOneBound_23
  have hLogEqMulNonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_8 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.algebraMapHeight w.algebraMapInProof E (Q + k) ≤ w.algebraMapInProof / 1000 * M₀ :=
    CastInjNegInjTheory.algebraMapBound_4 w E hk1Impl hQ1Impl hCardLeR hH hDz (hzDImpl.trans (mul_le_mul_of_nonneg_left hBB' hAlgebraMapNeZero.le))
      (mul_nonneg hAlgebraMapNeZero.le hMulNonneg_3) (by linarith)
  have hgood := addGtSupportMonomial w ω hω E Q hnb
  have hSmoothHypersurfacesEqIdx : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.sumR : ℝ) + 1) * (w.algebraMapInProof / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [hCardLeR]
    exact InvMulEqDivMulNonposOfNonnegOfTheory.algebraMapLePow_5 hS hSLeSubmoduleCompletion hΛ hPowEqLeTrans_70 hL2 (by linarith) hKStrictBound hR1 factorialInProof_189 hl1Impl hl2Impl hMulEqMaxLe hQR hLogLePow_12
      (by linarith) hdc hAlgebraMapLeS
  have hPowEqDivLeSelf : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) hzintInProof_3
  obtain ⟨P₁, hP₁, hMaxContactCoverDataIdentity, hSumBoundHgood⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.sumBound_12 ω hgood (by linarith) f₀ hf₀ hzintInProof_3
  have hMulEqBy_20 : f₀ P₁ ≤ 2 * e := by
    refine le_trans hSumBoundHgood ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (indepIff.1 hXY).1.1
  have hY : Loc Y := (indepIff.1 hXY).2.1.1
  have hHsizeIdentity : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * Ls ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => kLeLog hS hL2 hPowEqLeTrans_70 hLogEqLogNonneg_11 (hPl P hP) (hLogLeS P hP) hValueEqZero_15 hKStrictBound
  obtain ⟨hVolumeNeTop, hIntegrableEqBy, hSigmaIdentity⟩ := CastInjNegInjTheory.supportMonomialEqSum_3 w E naturalInProof_39 hQ1Impl
  have hSubMemIdeal : StepCondition (E.ringHomBound ((Q : L), 1)) E.sumR := ZeroFreeHalfPlane.leBotIffLtCeil hIntegrableEqBy
  have hzmImpl : ∀ v, (E.z v).firstMoment = z.firstMoment := fun v => by
    rw [hEqInProof_43, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq]
  have monicInProof_34 : |(E.ringHomBound ((Q : L), 1)).firstMoment| ≤ 2 * k := by
    rw [hSigmaIdentity, Finset.sum_congr rfl (fun v _ => hzmImpl v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hInlBoundBGt (Nat.cast_nonneg _)
  have logHeightLeNum := Ext.IsRat.smul (Ext.IsRat.isMaximalIffAlgebraMap hVolumeNeTop hSubMemIdeal) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← L2Filtration.eqOrNeFieldSimpEq] at logHeightLeNum
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hAlgebraMapNeZero.le, one_div]
  rw [hc] at logHeightLeNum
  have existsDenCast : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, hSqrt, hHzint_5⟩ := pairInProof_27 P₁ hP₁
  have hHzint_4 : P₁ ∈ w.submoduleAddSubmonoid := hω hP₁
  have hsz₁ := hHsizeIdentity P₁ hP₁
  have hgPImpl : ∀ v : Fin k, moveVar (g v) X = w.submoduleSubfieldZMod β X fun o => -((v : ℕ) : 𝓞 L) * w.submoduleInProof_5 β Y o := hSubmoduleSubfieldIdentity_2
  have hSupportMonomialData_2 : ∀ E' : BinaryForms.Data (w.A.res P₁).M k, E.ResCondition (w.pairNode P₁ hHzint_4) E' →
      dist (w.polynomialIdentity P₁ ((E.h w.W.mass).fiber (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P₁), ((1 : ℤ) : AlgebraicClosureZMod P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.polynomialIdentity P₁ ((E.h w.W.mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : AlgebraicClosureZMod P₁), ((1 : ℤ) : AlgebraicClosureZMod P₁))) ≤ 1 :=
    by
      intro E' hEImpl
      obtain ⟨h1, h2⟩ := hMaxContactCoverDataIdentity hHzint_4 E' hEImpl
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : MixedSampleSpace → ZMod ((P₁ : ℕ) ^ 1), w.DigitsCondition P₁ 1 (rankLeMinpoly S) E (w.submoduleInProof_5 β X) →
      dist (w.polynomialIdentity P₁ y) (w.derivationInProof.indicatorIdentity P₁ (fun μ => f μ / l.toNNReal) (digitAt (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := hzintInProof_2 P₁ hP₁
  have hHzint_3 : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (distLeMatrix_2 w hHzint_4 hk3 hHzint_3 hfm hl1Impl hfl hfμ hfsImpl hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ distMvPolynomial g hgPImpl E hEqInProof_43 naturalInProof_39 hAlgebraMapMembership hQ1Impl hSupportMonomialData_2 hSqrt hHzint_5).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have himageInProof := w.algebraMapInProof_5.algebraMapInProof_20 E hk1Impl (by omega : 1 ≤ R) hQ1Impl hAlgebraMapMembership hH naturalInProof_39
  have hSLeMul_2 : ∑ v, w.heightImpl (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hzDImpl (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have hErrBound := InvMulEqDivMulNonposOfNonnegOfTheory.algebraMapLePow_4 hS hL2 hLc hLogEqLogNonneg_11 hLogLeL_2 (hf₀ P₁) ha hLogEqLogNonneg_8 hLogLePow_12 hValueEqZero_15 hKStrictBound hR1 factorialInProof_189 hd1Impl hdc hAlgebraMapLeT
  rw [div_le_iff₀ existsDenCast] at hErrBound
  refine ⟨_, f₀, logHeightLeNum.mono ?_ ?_, hf₀, ?_, TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hgood hSmoothHypersurfacesEqIdx fun P hP boundedDegree_141 E₁ E₂ hE submoduleZMod_124 => ?_⟩
  · rw [hCardLeR, div_mul_eq_mul_div, one_mul, div_le_iff₀ existsDenCast]
    have h1 : (k : ℝ) * R + |(E.ringHomBound ((Q : L), 1)).firstMoment| ≤ k * (100 * l * Ls ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left factorialInProof_189 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * Ls ^ 2 + 6) ≤ k * l * (100 * Ls ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left hl1Impl (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * Ls ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 existsDenCast.le
    linarith
  · generalize hI1 : (∫ μ, (measurableNNReal k f μ : ℝ)) = SubDegCondition at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = countInProof at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ existsDenCast]
    have hm := mul_le_mul_of_nonneg_left hp₁ hLogEqLogNonneg_8
    have hmid : Real.log Q * (2 * SubDegCondition / l - countInProof / l) * (k * l) = Real.log Q * (k * (2 * SubDegCondition - countInProof)) := by
      field_simp
    have hexpImpl : (B + Real.log Q * (2 * SubDegCondition / l - countInProof / l) + l * Ls ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * SubDegCondition / l - countInProof / l) * (k * l) + l * Ls ^ 42 * (k * l) := by ring
    rw [hexpImpl, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hω hP
    have heightLeFinrank := hHsizeIdentity P hP
    have hSupportMonomialData : ∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition (w.pairNode P errInProof_14) E' →
        dist (w.polynomialIdentity P ((E.h w.W.mass).fiber (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.polynomialIdentity P ((E.h w.W.mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 := by
      intro E' hEImpl
      obtain ⟨h1, h2⟩ := boundedDegree_141 errInProof_14 E' hEImpl
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have hyP : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), w.DigitsCondition P 1 (rankLeMinpoly S) E (w.submoduleInProof_5 β X) →
        dist (w.polynomialIdentity P y) (w.derivationInProof.indicatorIdentity P (fun μ => f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E)) ≤ f₀ P := hzintInProof_2 P hP
    have coreInProof : k ≤ (P : ℕ) := by exact_mod_cast heightLeFinrank.1
    have := (distLeMatrix_2 w errInProof_14 hk3 coreInProof hfm hl1Impl hfl hfμ hfsImpl heightLeFinrank.2.1 heightLeFinrank.2.2.1 hX hY
      (hf₀ P) hyP distMvPolynomial g hgPImpl E hEqInProof_43 naturalInProof_39 hAlgebraMapMembership hQ1Impl hSupportMonomialData hE submoduleZMod_124).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [heightLeFinrank.2.2.2.1]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
