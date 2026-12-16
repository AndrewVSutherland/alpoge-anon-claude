module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
import P.GaloisPrimeEstimates.ParameterInequalities.NumberFieldIdentity
import P.ResidueConePoints.ProjectiveLinePoints.CastSuccEqMatrix
import P.ResidueConePoints.ProjectiveLinePoints.InrBound
import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint
import P.GaloisPrimeEstimates.ParameterInequalities.CardNeZero
import P.GaloisPrimeEstimates.ParameterInequalities.DistBound
import P.RationalPointApproximation.FamilyResidueBounds.PowBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

open Classical in
theorem matrixLeLab (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D)
    (h3 : 3 * τ ≤ matrixInProof_981) (u : 𝓞 L)
    (hu : ∀ v, lab • u ≠ ((cN v : ℤ) : 𝓞 L)) (logNumberField_3 : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (ht1Impl : 1 ≤ t) (ht : t ≤ matrixInProof_20) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : eventProbability (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ matrixInProof_981 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hMvPolynomialLeMax : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsIntegerStepWithin y (matrixInProof_105 matrixInProof_20 T) ∧ dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
      k * rangeIoiInr n b j lab A₀ t - 2 * matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.saturatedFiltration.matrixLimUnder (toF (matrixInProof_31 (lab • u))) y (matrixInProof_105 matrixInProof_20 T) := by
  have hT := hI.hT
  have hk := hI.hk
  have hMatrixBound_4 := hI.hMatrixBound_4
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0Impl : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.hMatrixLeR, sq_nonneg (matrixInProof_20 * T)]
  have hB0 : 0 ≤ B := le_trans (w.heightNonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have hOneBound_27 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have hDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hComputableGt : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, hOneBound_27, hDNonneg]
  have hHZ : ArithmeticProofFramework.ResidueGeometry.H Z ≤ 2 * T := by
    rw [hZImpl.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have hs2Impl : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [hs2Impl, hs0, hT]
  have hsTImpl : √(2 * T) ≤ T := by nlinarith only [hs2Impl, hs0, hT]
  have hHImpl : ArithmeticProofFramework.ResidueGeometry.H Z ≤ √(2 * T) ^ 2 := by rw [hs2Impl]; exact hHZ
  have hMain : 0 < √(2 * T) * t := by positivity
  have differentiableOnEqExp : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos hMain
  have hceil : matrixInProof_20 ^ 2 * T ^ 2 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := Nat.le_ceil _
  have hAddEqCeilLtAddOne : (matrixInProof_105 matrixInProof_20 T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 by positivity)
    unfold matrixInProof_105
    linarith only [this, hI.hMatrixLeR]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [differentiableOnEqExp])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [hs2Impl]
    have h3 : t ^ 2 ≤ matrixInProof_20 ^ 2 := by nlinarith only [ht, ht1Impl]
    have h4 : 40 * matrixInProof_20 ^ 2 * T + 3 ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have hTT : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have hB2 : 3 ≤ matrixInProof_20 ^ 2 := by nlinarith only [hMatrixBound_4]
      have := mul_le_mul_of_nonneg_left hTT (sq_nonneg matrixInProof_20)
      nlinarith only [this, hB2]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, distInProof_13, -, hyP⟩ := distBound_46 w hZImpl.1 hσ hHImpl ht1Impl hR₀
  have hHeightEqBy_4 : w.heightImpl y ≤ R := by
    have hClosedBallMembership : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.algebraMapInProof * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.hAlgebraMapLeT hClosedBallMembership
    have h2 : t * √(2 * T) ≤ matrixInProof_20 * T := mul_le_mul ht hsTImpl hs0 (by linarith only [hMatrixBound_4])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (matrixInProof_20 * T + matrixInProof_20 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) hT0Impl.le
    have h4 : T * (matrixInProof_20 * T + matrixInProof_20 + 1) ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have hMatrixIdentity_81 : 0 ≤ matrixInProof_20 * T := by nlinarith only [hT, hMatrixBound_4]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ matrixInProof_20 by linarith only [hMatrixBound_4]) hMatrixIdentity_81
      have hb : matrixInProof_20 ≤ matrixInProof_20 * T := by nlinarith only [hT, hMatrixBound_4]
      have hc : 1 ≤ matrixInProof_20 * T := by nlinarith only [hT, hMatrixBound_4]
      have lamInProof_86 : matrixInProof_20 * T + matrixInProof_20 + 1 ≤ matrixInProof_20 ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left lamInProof_86 hT0Impl.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.hMatrixLeR]
  have logMax_18 := IsGaloisHouseTheory.numberFieldIdentity lab u
  obtain ⟨E₁, hgzImpl, hlast, hz, hValueEqZero_16, hzlImpl, lastInProof_6, hexc⟩ := IsGaloisHouseTheory.castSuccEqMatrix_2 w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.differentiableOnEqExp hI.hAlgebraMapLeT hComputableGt hI.hΛ (lab • u) hu (by rw [logMax_18]; exact logNumberField_3) y hyf hyI hAddEqCeilLtAddOne hHeightEqBy_4
  have hLogEqBy_139 : ∀ v, Real.log (1 + NumberField.house (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have listHeightLog := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((lab • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [logMax_18, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, listHeightLog, hc0]
    calc Real.log (1 + NumberField.house (((lab • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [logNumberField_3, hI.differentiableOnEqExp v]
  have hcol := ω.inductionOnEmptyMem (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      cardNeZero_3 w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (hLogEqBy_139 v)
  have hUnivIdentity_9 := ω.inductionOnEmptyMem (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.hlab v
  have hCardEqBy_75 : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have hXBound_3 : 500 ≤ X := by rw [hX]; nlinarith only [hk0Impl, hS]
    have isometryInProof_8 : T ≤ X := by rw [hX]; nlinarith only [hk0Impl, hS, hR1, hB0, hT]
    have realInProof_48 : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [hk0Impl, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.hValuePos_5]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have hT2Impl : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [isometryInProof_8, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [hComputableGt, isometryInProof_8]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA hT2Impl (by positivity) (by positivity)
      exact mul_le_mul realInProof_48 hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have e5 : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, e5, hXBound_3]
    linarith only [h1, h2, hΛ]
  have hSmoothHypersurfacesEqIdx : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * logInProof_19 w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, hexc, h0, hCardEqBy_75]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hexc, h0, hCardEqBy_75]
  obtain ⟨P, errInProof_14, ⟨⟨hinj, distPolynomialIdentity⟩, naturalInProof_71⟩, hCore_32⟩ :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hI.hInjectiveGt hUnivIdentity_9) hcol)
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.primesOnePoint w ω hI.hω E₁).2) hSmoothHypersurfacesEqIdx
  obtain ⟨optionInProof_2, idealSpan_49⟩ := hI.submoduleZMod_7 P errInProof_14
  have hLeTransIdentity_2 : 0 ≤ e₁ := le_trans dist_nonneg (distPolynomialIdentity ⟨0, by omega⟩ (Finset.mem_univ _) optionInProof_2 idealSpan_49)
  have hSphereMembership := IsGaloisHouseTheory.inrBound_3 hI h3 errInProof_14 optionInProof_2 idealSpan_49 hinj (fun v => distPolynomialIdentity v (Finset.mem_univ _) optionInProof_2 idealSpan_49) u
    (fun v => naturalInProof_71 v (Finset.mem_univ _)) ht1Impl ht Z hZImpl hΘ κ hκ A₀ hMvPolynomialLeMax hA E₁ hgzImpl hlast hz
    (by rw [hzlImpl]; exact hyP P (hI.hω errInProof_14)) hCore_32
  have hgEImpl : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, hgzImpl, hI.hg]
  have hnc := ZeroFreeHalfPlane.lastBound_2 D E₁.toData hgEImpl hz hValueEqZero_16 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (matrixInProof_31 (lab • u)) := by rw [E₁.cast, hlast]
  rw [hgl, hzlImpl, lastInProof_6] at hnc
  have hny : radius y ≤ 3 + matrixInProof_20 * √(2 * T) := by
    have hF0 : 0 ≤ radius (entropyFiltration w.W Z) := RadialMetricAction.valueNonneg _
    have hF : radius (entropyFiltration w.W Z) ^ 2 = ArithmeticProofFramework.ResidueGeometry.H Z := radius_sq_entropyFiltration_eq_entropy hZImpl.1
    have hFs : radius (entropyFiltration w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact hHZ)
    have ht0Impl : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [ht1Impl])
    have hn : radius (t.toNNReal • entropyFiltration w.W Z) ≤ matrixInProof_20 * √(2 * T) := by
      rw [RadialMetricAction.valuationIdentity_3, ht0Impl]
      exact mul_le_mul ht hFs hF0 (by linarith only [hMatrixBound_4])
    have htriImpl := dist_triangle y (t.toNNReal • entropyFiltration w.W Z) 0
    simp only [radius] at htriImpl hn ⊢
    linarith only [htriImpl, hn, distInProof_13]
  have hNyNonneg : 0 ≤ radius y := RadialMetricAction.valueNonneg _
  have hRangeIoiIdentity : radius y ^ 2 ≤ 18 + 4 * matrixInProof_20 ^ 2 * T := by
    have h1 : radius y ^ 2 ≤ (3 + matrixInProof_20 * √(2 * T)) ^ 2 := pow_le_pow_left₀ hNyNonneg hny 2
    have h2 : (3 + matrixInProof_20 * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (matrixInProof_20 ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - matrixInProof_20 * √(2 * T))]
    rw [hs2Impl] at h2
    linarith only [h1, h2]
  have hMatrixCardEqBy : 0 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold matrixCard_3 binEntropyBound
    positivity
  have hMulEqJ : 10 * matrixInProof_20 ^ 2 * T + 1 ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold matrixCard_2
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [hLeTransIdentity_2]
      have : 0 ≤ matrixInProof_20 := by linarith only [hMatrixBound_4]
      positivity
    linarith only [hMatrixCardEqBy, this]
  have hMulLeT_2 : 10 ^ 6 ≤ matrixInProof_20 ^ 2 * T := by nlinarith only [hMatrixBound_4, hT]
  have hD : radius ((E₁.h w.W.mass).fiber ((0 : L), (1 : L))) ^ 2 = radius (E₁.toData.saturatedFiltration.fiber ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (radius ((E₁.h w.W.mass).fiber ((0 : L), (1 : L))) ^ 2 - radius (D.saturatedFiltration.fiber ((0 : L), (1 : L))) ^ 2) / 2 -
      radius y ^ 2 ≤ D.saturatedFiltration.matrixLimUnder (toF (matrixInProof_31 (lab • u))) y (matrixInProof_105 matrixInProof_20 T) := hnc
  have hG : 2 * k * rangeIoiInr n b j lab A₀ t - matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radius ((E₁.h w.W.mass).fiber ((0 : L), (1 : L))) ^ 2 - radius (D.saturatedFiltration.fiber ((0 : L), (1 : L))) ^ 2 := hSphereMembership
  refine ⟨y, hyI, distInProof_13, ?_⟩
  linarith only [hG, hA, hRangeIoiIdentity, hMulEqJ, hMulLeT_2]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
