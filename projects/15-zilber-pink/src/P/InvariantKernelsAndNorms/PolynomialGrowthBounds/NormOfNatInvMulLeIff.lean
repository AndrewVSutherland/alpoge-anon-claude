import P.InvariantKernelsAndNorms.FixedLocusForms.NormOfNatSubgroup
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open SiegelModularVarieties (Pt matrixSymplecticGroup PrimesPminLogPminData)
theorem hSHD_2 : MvPolynomialTopCondition_154 := by
  intro hS hD η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ hCutEqMin n
  obtain ⟨continuousGtFderiv, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (continuousGtFderiv + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof k k₀ κ f u₀ hk₀ hB hT hLe minimalPeriodInProof hBoundedContinuousFunction_3
  have hdetImpl : |(isKillingDistinct D.L ℤ).det| ≤ (X : ℤ) := by unfold PrimeMatrixCondition at hBC; exact hBC.2.2.2.2.1
  have hDrestrict := hD' D X hn boundedContinuousFunctionInProof_3 hdetImpl
  have hSc := hS' D ι X t boundedContinuousFunctionInProof_3 hn hBC hEx Γ Y B hstabInProof
  have hCNotMemAdjoin : cS + 1 ≤ (2 * cS + 10) * (continuousGtFderiv + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hk0Impl : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have hcKImpl : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have hdec : ∀ (K κ' : ℕ) (C : ℝ) (w : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < K → 1 ≤ C → mvPowerSeries_2 D Γ 1 K w →
      (∀ y ∈ D.X, idealEqLog D K w y ≤ C) → ∀ y ∈ D.X, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + K + κ' + 2) ^ continuousGtFderiv) y →
        idealEqLog D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy intermediateFieldAdjoin_53
    have hC0Impl : 0 < C := by linarith
    have hnCImpl : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hC0Impl.le]
    have hb : ∀ y ∈ subgroupRingAut D (matrixInProof_6 1), idealEqLog D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [normIdentity_18, hnCImpl]
      exact (inv_mul_le_iff₀ hC0Impl).mpr (by linarith [hwb y (matrixIff_7.mp hy)])
    have := hDrestrict Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) hstabInProof (subsemiringDep_16 D) (mul_one _) onePosLeRfl hK0
      (unfoldHy hw _) hb y (matrixIff_7.mpr hy) intermediateFieldAdjoin_53
    rw [normIdentity_18, hnCImpl] at this
    exact (inv_mul_le_iff₀ hC0Impl).mp this
  have hNormOfNat : ∀ y, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
      ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y := by
    intro y h h'
    exact h (unfoldCastNonneg_2 (Nat.pow_le_pow_left (by omega) _) h')
  have hPowIdentity_64 : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k (f i l) y ≤ 1 := by
    unfold ForAllDataFamCondition ForAllDataInProof at hLe; exact hLe
  have hGLeSize : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [addEqMul_15]
    have a := hBoundedContinuousFunction_3 y (yMembership_16 hy)
    have b := hPowIdentity_64 i l hl y hy
    have c0 := valueNonneg_87 D k₀ u₀ y
    have c1 := valueNonneg_87 D k (f i l) y
    nlinarith
  have hgSImpl : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l),
      ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
        idealEqLog D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy intermediateFieldAdjoin_53
    rw [addEqMul_15]
    have a := hdec k₀ (2 * κ + 2 * cS + 3) 1 u₀ hk0Impl le_rfl minimalPeriodInProof hBoundedContinuousFunction_3 y (yMembership_16 hy) (hNormOfNat y intermediateFieldAdjoin_53)
    have b := hPowIdentity_64 i l hl y hy
    have c1 := valueNonneg_87 D k (f i l) y
    rw [one_mul] at a
    calc idealEqLog D k₀ u₀ y * idealEqLog D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hExpIdentity_3 : NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    addGtMul_6 (unfoldInProof_4 hT (Nat.pow_le_pow_right hsB (by omega))) minimalPeriodInProof
  have hBZ : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv + 2) ^ cS ≤ B :=
    le_trans (powBoundInProof_934 (X + Y) k k₀ κ cS continuousGtFderiv) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hE
  have subalgebraInProof_4 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact expLePow_15 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, mvPowerSeries_2 D Γ 1 (k₀ + k) v ∧
      (∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
        idealEqLog D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, unfoldUnfoldMapMap, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact hGLeSize i l hl y hy
      · rw [valueEqZero_648]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, hvImpl, hv1, hv2Impl⟩ := ih (by omega)
      have intermediateFieldInProof_131 := subGt_6 hExpIdentity_3 hvImpl ((2 : ℂ) ^ j)
      have hunitInProof_8 : ForAllDataFamCondition D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold ForAllDataFamCondition ForAllDataInProof
        intro i l hl y hy
        rw [normIdentity_18, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * idealEqLog D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, hubImpl, hu2⟩ := hSc (k₀ + k) _ _ hcKImpl hBZ intermediateFieldInProof_131 hunitInProof_8
      unfold ForAllDataInProof at hu2
      have hPMemS : ∀ y ∈ D.X, ¬ SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y →
          idealEqLog D (k₀ + k) u y ≤ E := by
        intro y hy intermediateFieldAdjoin_53
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact hdec (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [hubImpl y hy]) y hy intermediateFieldAdjoin_53
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, unfoldHy_2 hvImpl (unfoldHy hu _), fun i l hl y hy => ?_,
        fun y hy intermediateFieldAdjoin_53 => ?_⟩
      · by_cases intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuousGtFderiv) y
        · have h2 : idealEqLog D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy intermediateFieldAdjoin_53
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : idealEqLog D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * idealEqLog D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold idealEqLog; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := hgSImpl i l hl y hy intermediateFieldAdjoin_53
          have b := hv2Impl y (yMembership_16 hy) intermediateFieldAdjoin_53
          have c := hPMemS y (yMembership_16 hy) intermediateFieldAdjoin_53
          have s1 := subLeAdd_10 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := addBound_316 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [normIdentity_18, hn2] at s2
          have hpowImpl : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have q1Impl : (2⁻¹ : ℝ) ^ j * idealEqLog D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have q2Impl : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 subalgebraInProof_4
          nlinarith
      · have b := hv2Impl y hy intermediateFieldAdjoin_53
        have c := hPMemS y hy intermediateFieldAdjoin_53
        have s2 := addBound_316 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [normIdentity_18, hn2] at s2
        have q1Impl : (2⁻¹ : ℝ) ^ j * idealEqLog D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, hvImpl, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, hvImpl, ?_⟩
  unfold ForAllDataFamCondition ForAllDataInProof
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (powLeExp_23 κ)
end PureShimura.FixedLocusForms
