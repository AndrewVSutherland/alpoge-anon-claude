module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatGtDist
public import P.RationalPointApproximation.RationalPointSteps.ResLeDist2
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.RealToNNRealCoeNnrealRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private lemma prevLeS {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    MaxLeMaxAntitoneTheory.prevImpl_2 g om i ≤ S := by
  unfold MaxLeMaxAntitoneTheory.prevImpl_2
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurableToNNReal {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (measurableInProof_42 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (toNNRealInProof_2 γ e om i) := by
  unfold toNNRealInProof_2 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.prevImpl_2
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (measurableInProof_42.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurableToNNReal_2 {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (toNNRealInProof_3 e om i) := by
  unfold toNNRealInProof_3 MaxLeMaxAntitoneTheory.toNNRealInProof_3
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem lamGtToNNReal {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : MeasurableCondition i₀ om) (realInProof_97 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : lamInProof ω S n (fun _ => ![om, om]) V) :
    lamInProof ω S n (fun _ => ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om]) V := by
  obtain ⟨hmeas, -, hanti, hzeroImpl⟩ := hom
  have hS1 : 1 ≤ S := by have := realInProof_97 0 0; have := (om 0 0).2; linarith
  have hXLeMax : ∀ i μ, (toNNRealInProof_2 γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold toNNRealInProof_2 MaxLeMaxAntitoneTheory.toNNRealInProof_2
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := prevLeS (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => realInProof_97 j μ) i
    have h2 := realInProof_97 i μ
    linarith
  have hCardEqBy_4 : ∀ i μ, (toNNRealInProof_3 e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold toNNRealInProof_3 MaxLeMaxAntitoneTheory.toNNRealInProof_3
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := realInProof_97 i μ
    have h2 := realInProof_97 (i + 1) μ
    linarith
  have hX : MeasurableCondition n (toNNRealInProof_2 γ e om) := by
    refine ⟨measurableToNNReal measurableInProof_42 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact hXLeMax m μ
    · unfold toNNRealInProof_2 MaxLeMaxAntitoneTheory.toNNRealInProof_2
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : MaxLeMaxAntitoneTheory.prevImpl_2 (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [MaxLeMaxAntitoneTheory.prevImpl_2]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ MaxLeMaxAntitoneTheory.prevImpl_2 (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold MaxLeMaxAntitoneTheory.prevImpl_2
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have z1Impl := hzeroImpl m (by omega)
      have z2Impl := hzeroImpl (m - 1) (by omega)
      simp [toNNRealInProof_2, MaxLeMaxAntitoneTheory.toNNRealInProof_2, MaxLeMaxAntitoneTheory.prevImpl_2, hm0, z1Impl, z2Impl, he₀]
  have hY : MeasurableCondition n (toNNRealInProof_3 e om) := by
    refine ⟨measurableToNNReal_2 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact hCardEqBy_4 m μ
    · unfold toNNRealInProof_3 MaxLeMaxAntitoneTheory.toNNRealInProof_3
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have z1Impl := hzeroImpl m (by omega)
      have z2Impl := hzeroImpl (m + 1) (by omega)
      simp [toNNRealInProof_3, MaxLeMaxAntitoneTheory.toNNRealInProof_3, z1Impl, z2Impl, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P errInProof_14 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P errInProof_14
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact hXLeMax m μ
    · exact hCardEqBy_4 m μ



theorem valuationLeOne_9 {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hLogLeS_2 : Real.log G ≤ S) (hσ : 1 ≤ σ) (ballInProof_13 : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hG0Impl : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul algebraMapInProof_146.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos algebraMapInProof_146
  have hLogEqLogNonneg_44 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hLogEqLogNonneg_75 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith

theorem logLePow_10 {S G σ lam ρ₀ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hLogLeS_2 : Real.log G ≤ S) (hσ : 1 ≤ σ)
    (ballInProof_13 : σ ≤ S) (hlam : 1 ≤ lam) (hLamLeG : lam ≤ G) (hSizeLePow : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have hLogEqLogNonneg_44 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hL0Impl : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) hLamLeG
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have frameInProof_2 : 1 ≤ S ^ 3 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t2 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) hLogLeS_2 hLogEqLogNonneg_44 (by positivity)
  have t3Impl : 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 80 * (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul (by linarith) hL' hL0Impl (by positivity)
  have mvPolynomialInProof_11 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqBy_99 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have memComplSingletonIff_5 : (10 ^ 6 : ℝ) ≤ S ^ 25 := by
    calc (10 ^ 6 : ℝ) ≤ 100 ^ 25 := by norm_num
      _ ≤ S ^ 25 := pow_le_pow_left₀ (by norm_num) hS 25
  have hPowBound_74 : S ^ 30 = S ^ 5 * S ^ 25 := by ring
  have h5 : 0 ≤ S ^ 5 := by positivity
  have key : 10 ^ 6 * S ^ 5 ≤ S ^ 30 := by
    rw [hPowBound_74, mul_comm (10 ^ 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left memComplSingletonIff_5 h5
  have e2 : 4 * 10 ^ 4 * (4 * S ^ 3) * S = 160000 * S ^ 4 := by ring
  have e3Impl : 80 * (17 * S ^ 3) * (202 * S ^ 2) = 274720 * S ^ 5 := by ring
  nlinarith



private lemma sqrtBound_16 {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have e3Impl : S ^ 3 = S * S ^ 2 := by ring
  have e4 : S ^ 4 = S * S ^ 3 := by ring
  have subNeZero : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have frameInProof_12 : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [e3Impl]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [e4]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [subNeZero]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem logBound_42 {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (hSLeSubmoduleCompletion : S ^ 50 ≤ G)
    (hLogLeS_2 : Real.log G ≤ S) (hσ : 1 ≤ σ) (ballInProof_13 : σ ≤ S) (hHn : Real.log Hn ≤ S) (hk : 0 ≤ k) (hKMembership_2 : k ≤ G)
    (ht₀ : 1 ≤ t₀) (zeroLeCardDistinct : k * t₀ = lam) (hLamLeG : lam ≤ G) (hLe_95 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, p3Impl, primrecGtPair, hLowerIdentity⟩ := sqrtBound_16 hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hPowEqLeTrans_10 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hSLeSubmoduleCompletion
  have hPowEqPowLePowRight_107 : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have hPowEqLeSelfPow_37 : G ≤ G ^ 3 := le_self_pow₀ hG1Impl (by norm_num)
  have hG2Impl : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hG0Impl.le
  have hPowIdentity_239 : G ^ 3 = G * G ^ 2 := by ring
  have hLogEqLogNonneg_23 : 0 ≤ Real.log G := Real.log_nonneg hG1Impl
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← zeroLeCardDistinct]; ring
    rw [h1, hPowIdentity_239]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right hLamLeG (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hG0Impl.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) hLogLeS_2 hLogEqLogNonneg_23 (by positivity)
    have e5 : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have hMulNonneg_3 : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [hPowIdentity_239]
    exact mul_le_mul hLamLeG hB' hMulNonneg_3 hG0Impl.le



theorem powLeLam_4 {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (hSLeSubmoduleCompletion : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (hLamBound_8 : t₀ ≤ lam) (hk : 0 ≤ k) (hKMembership_2 : k ≤ G) (hLe_106 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with hxdef
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [hxdef, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have hSLeStep : S * x = 1 := by rw [hxdef]; field_simp
  have hPowEqPowLePowRight_9 : 0 < S ^ 50 := by positivity
  have hG0Impl : 0 < G := lt_of_lt_of_le hPowEqPowLePowRight_9 hSLeSubmoduleCompletion
  have hLe_48 : G⁻¹ ≤ x ^ 50 := by
    rw [hxdef, inv_pow]
    exact inv_anti₀ hPowEqPowLePowRight_9 hSLeSubmoduleCompletion
  have hInvNonnegIdentity_2 : 0 ≤ G⁻¹ := inv_nonneg.mpr hG0Impl.le
  have mvPolynomialInProof_11 : 0 < S ^ 4 := by positivity
  have ht0Impl : 0 < t₀ := lt_of_lt_of_le mvPolynomialInProof_11 ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [hxdef, inv_pow]
    exact inv_anti₀ mvPolynomialInProof_11 ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ ht0Impl hLamBound_8).trans hti
  have hLinearIndependentEqEqv : 0 ≤ lam⁻¹ := inv_nonneg.mpr (ht0Impl.trans_le hLamBound_8).le
  have hsnInProof : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h6Impl : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, hSLeStep]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have hMulEqBy_92 : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hG0Impl]; exact hKMembership_2
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right hMulEqBy_92 hInvNonnegIdentity_2
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have hPowLeX : 0 < x ^ 9 := by positivity
      have hOrderBound : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have idealInProof_67 : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left hOrderBound hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs hPowLeX.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ hInvNonnegIdentity_2 hLe_48 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


end ZeroFreeHalfPlane.RealToNNRealCoeNnrealRealTheory
