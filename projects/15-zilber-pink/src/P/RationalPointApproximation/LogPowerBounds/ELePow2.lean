module
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.SqrtLeAdd
public import P.ResidueConePoints.DigitShiftInvariance.DistBound
public import P.LocalDegreesAtPrimes.PadicLogBounds.LogBound
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2
public import P.GaloisReductionEstimates.PrimeDigitCones.LocIdentity
public import P.RationalPointApproximation.LogPowerBounds.DistLeMatrix2
public import P.LocalDegreesAtPrimes.PadicLogBounds.AddGtSupportMonomial
public import P.RationalPointApproximation.LogPowerBounds.LogLePow2
public import P.RationalPointApproximation.LogPowerBounds.LogLePow
public import P.RationalPointApproximation.LogPowerBounds.KLeLog
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

set_option maxHeartbeats 800000 in
theorem eLePow : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : MixedSampleSpace → ZMod q₀) (Y : MixedSampleSpace → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    IsUniformLocal (pairVariables X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), ZModCondition_2 (rankLeMinpoly S) E (lieLeNorm X) →
      dist (w.A.reduceFiltration P y) (w.indicatorIdentity P (fun μ => f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), IsUniformLocal (pairVariables E E₀) ∧
      ∀ v : ℕ, v < k → ZModCondition_2 (rankLeMinpoly S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -(v : ℤ) * lieLeNorm Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.EvalGtNcardCondition (S ^ 9)⁻¹ fun P => ∀ E E₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), IsUniformLocal (pairVariables E E₀) →
        (∀ v : ℕ, v < k → ZModCondition_2 (rankLeMinpoly S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -(v : ℤ) * lieLeNorm Y o))) →
        dist (w.A.reduceFiltration P u) (w.indicatorIdentity P (fun μ => measurableNNReal k f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E) ⊞₂
          w.indicatorIdentity P (fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc hLogBound_40 hLogLeS hLogEqLogNonneg_11 hl2Impl hfm hfl hfμ hfsImpl hPl hk3
    hKStrictBound hQ1Impl hLogLePow_12 hB he hXY hy hR₀ hf₀ hzintInProof_3 hzintInProof_2 pairInProof_27
  have hS : 100 ≤ S := hreg.1
  have hSLeSubmoduleCompletion : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have hNeInProof : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hl1Impl : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hLogEqLogNonneg_11
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hLogLeL_2 : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := hLogLeS P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log hAlgebraMapNeZero h3
    linarith
  have hk1Impl : 1 ≤ k := by omega
  have hValueEqZero_15 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1Impl
  obtain ⟨z, N, hzintInProof, hzint, hN, hInlBoundBGt, hzDImpl, distMvPolynomial⟩ := supportMonomialLeDist_2 w.bGt hy hl1Impl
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
  have factorialInProof_189 : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [hSubmoduleConditionEqMaxSubmodule]
    nlinarith
  choose g hSubmoduleSubfieldIdentity_2 hMulMemDep using fun v : Fin k => locIdentity_20 hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.IsFiniteStepGenerated (g v • z) := fun v => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact hzintInProof.valuationStrictBound _
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (g v • z) R := fun v => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot hLogLeR_2 _
  set E := TranscendentalAevalCondition.dataExtIff (fun v => g v • z) R hfin hint with hBallIdentity_2
  have hEqInProof_43 : ∀ v, E.z v = g v • z := fun v => rfl
  have naturalInProof_39 : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have hAlgebraMapMembership : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have hCardLeR : (E.sumR : ℝ) = k * R := by
    simp [BinaryForms.Data.sumR, hAlgebraMapMembership]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [hEqInProof_43, GaussianGeometry.arithmeticActionLeftMulMatrix, ArakelovDegree.actNatAbsEq _ _ hzintInProof]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with hOneBound_23
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.logInProof_14 2000 E p ≤ M₀ := by
    intro p hp
    unfold ArakelovDegree.logInProof_14
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hCardLeR, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left hzDImpl (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have hLogEqMulNonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_8 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hLogEqBy_150 : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left hQ1Impl]
    linarith
  have hLogEqBy_184 : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le hk1Impl
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have hgood := addGtSupportMonomial w ω E Q (hnb _ hLogEqBy_150) fun v => hnb _ (hLogEqBy_184 v)
  have hSmoothHypersurfacesEqIdx : ((k : ℝ) + 1) * (4 * ((E.sumR : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [hCardLeR]
    exact logLePow_35 hS hSLeSubmoduleCompletion hΛ hLc hL2 (by linarith) hKStrictBound hR1 factorialInProof_189 hl1Impl hl2Impl hB hQR hLogLePow_12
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
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => kLeLog hS hL2 hLc hLogEqLogNonneg_11 (hPl P hP) (hLogLeS P hP) hValueEqZero_15 hKStrictBound
  have hprime : ∀ P ∈ ω.S, (∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition P E' →
        dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1) →
      ∀ {E₁ E₂ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)}, IsUniformLocal (pairVariables E₁ E₂) →
      (∀ v : ℕ, v < k → ZModCondition_2 (rankLeMinpoly S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -(v : ℤ) * lieLeNorm Y o))) →
      dist (w.A.reduceFiltration P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.ringHomBound (atTopElim ((Q : ℤ), 1))).shiftByNegFirstMoment))
          (w.indicatorIdentity P (fun μ => measurableNNReal k f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₁) ⊞₂
            w.indicatorIdentity P (fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (atTopElim (-((v : ℕ) : ℤ), 1))) - radius (E.ringHomBound (atTopElim ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP boundedDegree_141 E₁ E₂ hE submoduleZMod_124
    have heightLeFinrank := hHsizeIdentity P hP
    exact distLeMatrix_2 w hk3 (by exact_mod_cast heightLeFinrank.1) hfm hl1Impl hfl hfμ hfsImpl heightLeFinrank.2.1 heightLeFinrank.2.2.1 hX hY (hf₀ P)
      (hzintInProof_2 P hP) distMvPolynomial g hSubmoduleSubfieldIdentity_2 E hEqInProof_43 naturalInProof_39 hAlgebraMapMembership hQ1Impl boundedDegree_141 hE submoduleZMod_124
  set F := E.ringHomBound (atTopElim ((Q : ℤ), 1)) with hArgIdentity
  have hoff := TranscendentalAevalCondition.dataCast E naturalInProof_39 hQ1Impl
  have hVolumeNeTop : w.A.IsFiniteStepGenerated F := ArithmeticGaussianGeometry.imageSubset E.toData E.fin _
  have hSubMemIdeal : StepCondition F E.sumR := Lift.leBotIffLtCeil (IsCoprimePadicValIntTheory.onePointInfty E hoff)
  have hzmImpl : ∀ v, (E.z v).firstMoment = z.firstMoment := fun v => by
    rw [hEqInProof_43, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq]
  have monicInProof_34 : |F.firstMoment| ≤ 2 * k := by
    rw [hArgIdentity, IsCoprimePadicValIntTheory.sumIdentity_3 E hoff, Finset.sum_congr rfl (fun v _ => hzmImpl v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hInlBoundBGt (Nat.cast_nonneg _)
  have logHeightLeNum := IsRat.smul w.bGt (IsRat.isMaximalIffAlgebraMap w.bGt hVolumeNeTop hSubMemIdeal) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← L2Filtration.eqOrNeFieldSimpEq] at logHeightLeNum
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hAlgebraMapNeZero.le, one_div]
  rw [hc] at logHeightLeNum
  have existsDenCast : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, hSqrt, hHzint_5⟩ := pairInProof_27 P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ hMaxContactCoverDataIdentity hSqrt hHzint_5).2
  have himageInProof := logBound_152 w.bGt E hk1Impl (by omega : 1 ≤ R) hQ1Impl hAlgebraMapMembership hH naturalInProof_39
  have hSLeMul_2 : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hzDImpl (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have hErrBound := logLePow_19 hS hL2 hLc hLogEqLogNonneg_11 hLogLeL_2 (hf₀ P₁) ha hLogEqLogNonneg_8 hLogLePow_12 hValueEqZero_15 hKStrictBound hR1 factorialInProof_189
  rw [div_le_iff₀ existsDenCast] at hErrBound
  have hsz₁ := hHsizeIdentity P₁ hP₁
  refine ⟨_, f₀, logHeightLeNum.mono ?_ ?_, hf₀, ?_, TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hgood hSmoothHypersurfacesEqIdx fun P hP boundedDegree_141 E₁ E₂ hE submoduleZMod_124 => ?_⟩
  · rw [hCardLeR, div_mul_eq_mul_div, one_mul, div_le_iff₀ existsDenCast]
    have h1 : (k : ℝ) * R + |F.firstMoment| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left factorialInProof_189 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left hl1Impl (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 existsDenCast.le
    linarith
  · generalize hI1 : (∫ μ, (measurableNNReal k f μ : ℝ)) = SubDegCondition at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = countInProof at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ existsDenCast]
    have hm := mul_le_mul_of_nonneg_left hp₁ hLogEqLogNonneg_8
    have hmid : Real.log Q * (2 * SubDegCondition / l - countInProof / l) * (k * l) = Real.log Q * (k * (2 * SubDegCondition - countInProof)) := by
      field_simp
    have hexpImpl : (B + Real.log Q * (2 * SubDegCondition / l - countInProof / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * SubDegCondition / l - countInProof / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [hexpImpl, hmid]
    try rw [← hArgIdentity] at himageInProof
    try rw [← hArgIdentity] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP boundedDegree_141 hE submoduleZMod_124).1
    linarith [(hHsizeIdentity P hP).2.2.2.1]

end ZeroFreeHalfPlane
