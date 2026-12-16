module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ScIdentity
public import P.ResidueBoxFamilies.GaloisShiftParameters.LogBound3
public import P.ResidueBoxFamilies.GaloisShiftParameters.LogLogCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.ExistsScIndepCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem addBound_578 (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem powBoundInProof_1088 {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem mulLePow_109 {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (hv0Impl : 0 ≤ v) (hvImpl : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu hvImpl hv0Impl (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := powBoundInProof_1088 hx hab

set_option maxHeartbeats 800000 in
theorem hcomapMax (hH : NeZeroMeasurableConditionCondition) (hP : NeZeroAlgebraMapCondition) (hG : ArtinLSeriesCondition_11) (hC : ACondition) : ArtinLSeriesCondition_7 := by
  obtain ⟨hScInProof_38, cp, hcp, hP1⟩ := hP
  obtain ⟨hHcomap_2, C₃, hcomapImpl⟩ := hC
  obtain ⟨c₂, cG, hRpowNatCast_3, hG1Impl⟩ := valueNonneg_198 hG (max C₃ 0)
  obtain ⟨c₂', computableInProof_144, -, hG2Impl⟩ := valueNonneg_198 hG 1
  obtain ⟨c₄, hMapSubLeIdentity⟩ := existsScIndepCondition
  obtain ⟨hScIdentity_24, hQ1Impl⟩ := scIdentity_3 hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = hScInProof_38 + hHcomap_2 + cG + computableInProof_144 + c₄ + hScIdentity_24 + 20 := ⟨_, rfl⟩
  obtain ⟨cS, hScInProof_60, hMvPolynomialIdentity_37⟩ := hQ1Impl ce (by omega)
  intro β₀ hβ₀ hLe_68
  obtain ⟨c₁, cr, CC, hc₁, hcrImpl, submoduleMatrix_8⟩ := hcomapImpl ce (by omega) β₀ cp hβ₀ hLe_68 hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ hValuePos_4 hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have hScInProof_4 : 6 ≤ K := by omega
  have hScInProof_21 : (6 : ℝ) ≤ K := by exact_mod_cast hScInProof_4
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', hSubmoduleMatrixMax, -, hC3⟩ := submoduleMatrix_8 ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (computableInProof_144 + cS) hValuePos_4
  obtain ⟨hHdimLe_3, -, hdimLe⟩ := hP2 ϑ (A' + 1) hValuePos_4
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max hHdimLe_3 hSubmoduleMatrixMax) (max ((K : ℝ) * ((cG + computableInProof_144 : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have hLeMaxLeftIdentity_25 : hHdimLe_3 ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hLeMaxRightIdentity_39 : hSubmoduleMatrixMax ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hAddEqBy_202 : (K : ℝ) * ((cG + computableInProof_144 : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hAddEqLeMaxRight_3 : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hLeAddOfNonnegLeftIdentity : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans hAddEqBy_202
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, hHdimLe_2, modularGroup⟩ := hdimLe a
  obtain ⟨ofRealIdentity_2, matrixIdentity_56⟩ : ∃ ofRealIdentity_2 : ℝ, ofRealIdentity_2 = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨hSubmoduleMatrix_4, mvPolynomialBound, submoduleMatrix_21⟩ := hC3 ofRealIdentity_2
  obtain ⟨a₄, hHahnSeriesIdentity_3⟩ : ∃ a₄ : ℝ, a₄ = max hSubmoduleMatrix_4 (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨elimInProof_8, haM⟩ : ∃ elimInProof_8 : ℝ, elimInProof_8 = max a₁ hSubmoduleMatrix_4 + 2 := ⟨_, rfl⟩
  have hMatrixIdentityIdentity_12 : a ≤ ofRealIdentity_2 := by rw [matrixIdentity_56]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hMatrixIdentityIdentity_7 : a₁ ≤ ofRealIdentity_2 := by rw [matrixIdentity_56]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hMulEqMatrixIdentity_2 : 3 * (K : ℝ) ≤ ofRealIdentity_2 := by rw [matrixIdentity_56]; exact le_max_right _ _
  have hAddEqLeMaxLeft_3 : hSubmoduleMatrix_4 + 1 ≤ a₄ := by rw [hHahnSeriesIdentity_3]; linarith [le_max_left hSubmoduleMatrix_4 (3 * (K : ℝ))]
  have hMulEqLeMaxRight_5 : 3 * (K : ℝ) ≤ a₄ := by rw [hHahnSeriesIdentity_3]; linarith [le_max_right hSubmoduleMatrix_4 (3 * (K : ℝ))]
  have hAddEqLeMaxLeft : a₁ + 2 ≤ elimInProof_8 := by rw [haM]; linarith [le_max_left a₁ hSubmoduleMatrix_4]
  have hAddEqLeMaxRight_2 : hSubmoduleMatrix_4 + 2 ≤ elimInProof_8 := by rw [haM]; linarith [le_max_right a₁ hSubmoduleMatrix_4]
  obtain ⟨countableAlgebraicNumbers, hBoundedDegreeIdentity_3⟩ : ∃ countableAlgebraicNumbers : ℕ, countableAlgebraicNumbers =
      hScInProof_60 * (ce + (hHdimLe_2 + mvPolynomialBound + c₄) + (cG + computableInProof_144) + cS + K + ⌈a⌉₊ + ⌈elimInProof_8⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈ofRealIdentity_2⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + computableInProof_144 + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨hDegreeStrictBound, hAddBound_56, hAddBound_58, hAddBound_61⟩ := hBoundedDegreeIdentity_3 ▸ addBound_578
    (hScInProof_60 * (ce + (hHdimLe_2 + mvPolynomialBound + c₄) + (cG + computableInProof_144) + cS + K + ⌈a⌉₊ + ⌈elimInProof_8⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈ofRealIdentity_2⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + computableInProof_144 + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, countableAlgebraicNumbers, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := modularGroup B
  obtain ⟨x₂, hx₂⟩ := submoduleMatrix_21 B
  obtain ⟨x₃, hx₃⟩ := hMvPolynomialIdentity_37 (hHdimLe_2 + mvPolynomialBound + c₄) (cG + computableInProof_144) K (by omega) ϑ h₀ a elimInProof_8 hValuePos_4 hAddEqBy_202 countableAlgebraicNumbers hDegreeStrictBound B
  obtain ⟨x₄, hSubalgebraEqLeTrans_4⟩ := maxLog_3 C₃ c₂ cG cS hG1Impl CP ϑ A' ofRealIdentity_2 h₀ countableAlgebraicNumbers hValuePos_4 (by linarith) hAddEqLeMaxRight_3 hAddBound_56 B
  obtain ⟨hLogBound_135, hRpowAdd⟩ := logBound_346 c₂ CP ϑ hValuePos_4
  obtain ⟨x₅, hSubalgebraEqLeTrans_8⟩ := logLogCondition c₂' computableInProof_144 cS hG2Impl ϑ A a₄ (2 * max CC 0) K countableAlgebraicNumbers hValuePos_4 hScInProof_4 hAK hMulEqLeMaxRight_5 hAddBound_58 B
  obtain ⟨x₆, hSubalgebraEqLeTrans_9⟩ := hMapSubLeIdentity A a₄ ce cS countableAlgebraicNumbers (by omega) hAddBound_61 B
  obtain ⟨x₈, hLogBound_129⟩ := logBound_239
  obtain ⟨x₇, hMaxInProof_6⟩ := eLeLog (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ hValuePos_4 hβ₀ hLe_68
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max hLogBound_135 x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, hPowLeX_3⟩, ⟨hScInProof_34, hSubalgebraEqLeTrans_2⟩, hLogHeightEqBy, hKeyIdentity_2, hSubalgebraEqPowNonneg, hLeTransIdentity_6⟩ := hx
  have hx1Impl : (1 : ℝ) ≤ x := by linarith only [hLeTransIdentity_6]
  have hx0 : (0 : ℝ) < x := by linarith only [hLeTransIdentity_6]
  have hLogLeLx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, hLeTransIdentity_6]
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have hByIdentity_68 : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith only [hLeAddOfNonnegLeftIdentity])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hLeTransIdentity_6
    linarith only [hη₂, h1, h2]
  have hPadicValIntIdentity : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1Impl hValuePos_4.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast hPadicValIntIdentity
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1Impl (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [hLeTransIdentity_6]
    linarith only [this, hnx]
  have hMemOpenIdentity : η ≤ x ^ (-hHdimLe_3) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith only [hLeMaxLeftIdentity_25]))
  have hIsIrreducibleEqGenericPointMem : η ≤ x ^ (-hSubmoduleMatrixMax) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith only [hLeMaxRightIdentity_39]))
  have hPowEqRpowLeRpowOfExponentLe_4 : x ^ (-ofRealIdentity_2) ≤ η := (Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith only [hMatrixIdentityIdentity_12])).trans hη₁
  obtain ⟨m, Λ, fractionRingMvPolynomial_13, frameFrame, iN, f, G, e₀, hcmImpl, hmn, hWfImpl, hPl, hfm, hΛ, hDivisorsImageIdentity_7, hDivisorsImageIdentity_8, he₀, hPW⟩ :=
    hx₁ x hx1 η hη₁ hMemOpenIdentity n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have hv0Impl : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [hLogLeLx])
  have hMaxEqHG : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have hMaxEqBy_25 : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one hv0Impl
    rw [hG']; linarith only [this, hLogLeLx]
  have hCardEqRpowLeRpowOfExponentLe : (Fintype.card Λ : ℝ) ≤ x ^ ofRealIdentity_2 := hΛ.trans (Real.rpow_le_rpow_of_exponent_le hx1Impl hMatrixIdentityIdentity_7)
  have hmodImpl := hRpowAdd x hScInProof_34 n hn₁ hn₂ m G e₀ hmn hDivisorsImageIdentity_8 he₀
  obtain ⟨side, hs1, hs2Impl, r, N, M', g, k₀, realInProof_104, hSideHM_2, hrn, hN, hM', hNM, hgr, hTotalDegreeLeG, hk₀, hSideHM, hEvalEqZero, hENNRealGt,
    hbEq_2, smoothCurve_4⟩ := hx₂ x hx2 η hPowEqRpowLeRpowOfExponentLe_4 hIsIrreducibleEqGenericPointMem n hn₁ hn₂ m Λ f e₀ G G' hcmImpl hmn hCardEqRpowLeRpowOfExponentLe hWfImpl hPl hfm hmodImpl hMaxEqBy_25
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos hcrImpl (by linarith only [hPadicValIntIdentity])) hSideHM_2
    have h0Impl : 0 < r := by exact_mod_cast h0
    omega
  have hPowEqBy_673 : (realInProof_104 : ℝ) ≤ x ^ 2 := by
    have h1 : (realInProof_104 : ℝ) ≤ ((realInProof_104 + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, hbEq_2, hLogBound_129 x hSubalgebraEqPowNonneg n hn₂]
  have hMulMemAdjoin := addEqIco_2 β₀ η n r N g k₀ hrn hgr hEvalEqZero
  have hPowIdentity_558 : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith only [hAddEqLeMaxLeft_3]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, hMulMemAdjoin.1, by rw [hMulMemAdjoin.2]; exact hENNRealGt, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact mulLePow_109 hx1Impl hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [hAddEqLeMaxLeft_3, hMulEqLeMaxRight_5, hScInProof_21])
  · intro q _ hq1Impl hq2Impl w sc h hS J
    obtain ⟨sc', hn', hT', hY', heImpl, hByIdentity, hSE, hxTImpl, hLLeY, hTY, hSubmoduleDepMembership, hMaxEqBy_2, hSup, hNeZeroMeasurableCondition⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ hSideHM
    have hHaIdentity_2 : x ^ countableAlgebraicNumbers ≤ sc'.T := by rw [hT']; exact hxTImpl
    have hLogEqHY : 0 < Real.log sc'.Y := by rw [hY']; exact hLLeY
    have hLogEqHT_2 : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact hSubmoduleDepMembership
    obtain ⟨hScExp_2, hScExp_3⟩ := hPW w sc' (h * Real.exp (-(k₀ * η))) (hSE hHdimLe_2 (by omega)) hn'
    have hLeTransIdentity : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ hx1Impl (by omega))
    have hMLeP : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ elimInProof_8 := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact mulLePow_109 hx1Impl hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [hAddEqLeMaxLeft])
    have hLeRflIdentity_33 := hMaxEqBy_2 cG (by omega) _ le_rfl hLeTransIdentity _ hMLeP
    obtain ⟨E₁, ρ₁, hScInProof_31, ε₁, U₁, δ₁, hSqrtEqMulNonneg_5, hScInProof_61, hValuesCard, hSizeLePow, hU₁, hε₁, ho₁, hδ₁, hScInProof_59⟩ :=
      hSubalgebraEqLeTrans_4 x hPowLeX_3 η hValueNonneg_21 hη₂ n hn₁ hn₂ w sc' _ hn' hHaIdentity_2 hLogEqHY hLogEqHT_2 hYB' hSup m Λ f G e₀ side hmn hWfImpl hfm hCardEqRpowLeRpowOfExponentLe
        hDivisorsImageIdentity_7 hDivisorsImageIdentity_8 he₀ hScExp_2 hs1 hs2Impl hLeRflIdentity_33 hScExp_3
    obtain ⟨hScExp_4, hScExp⟩ := smoothCurve_4 w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ hScInProof_31 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE mvPolynomialBound (by omega)) hn'
    obtain ⟨S₂⟩ := hScExp hSqrtEqMulNonneg_5 hValuesCard hSizeLePow rfl hU₁ hε₁ ho₁ hδ₁ hScInProof_59
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg hPadicValIntIdentity)
    have hMaxEqLeMaxRight_15 : 0 ≤ max CC 0 := le_max_right _ _
    have hMaxEqLeMaxRight_16 : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [hSqrtEqMulNonneg_5, hL]
    have hLogLeAdd_2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [hPadicValIntIdentity])).trans (by linarith only [])
    have hOneLeLog_2 : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left hLogLeAdd_2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have hEcImpl : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [hValuesCard, hOneLeLog_2]) hMaxEqLeMaxRight_15
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have lamInProof_80 : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ elimInProof_8 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact mulLePow_109 hx1Impl hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [hAddEqLeMaxRight_2])
    have hLeRflIdentity_57 := hMaxEqBy_2 computableInProof_144 (by omega) _ hLeTransIdentity le_rfl _ lamInProof_80
    obtain ⟨EsImpl, E, ρ, o, ε, hScInProof_30, hScInProof_32, hE0, hE1, hModularFormEqBy, kInProof, hTsupportEqBallSubsetBall, hONonneg_2, hOLePow, hε0, hMulLeOne_6, ⟨S₃⟩⟩ :=
      hSubalgebraEqLeTrans_8 x hSubalgebraEqLeTrans_2 η hValueNonneg_21 n hn₁ hn₂ w sc' _ hn' hHaIdentity_2 hLogEqHY hLogEqHT_2 hYB' hSup q hq1Impl hq2Impl r N M' g realInProof_104 G' _ hrn hN hM'
        hTotalDegreeLeG hgr hPowIdentity_558 hbEq_2 hMaxEqHG hScExp_4 hEcImpl hLeRflIdentity_57 S₂
    have hScInProof_19 : 1 ≤ countableAlgebraicNumbers := by omega
    have hTBound_2 : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ hx1Impl hScInProof_19
      rw [pow_one] at this; linarith only [this, hS.tEqLeSelfPowLe, hLeTransIdentity_6]
    have listHeightLog : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [hTBound_2]) _) hS.hPowLeH
    have hScIdentity_20 := hSubalgebraEqLeTrans_9 x hLogHeightEqBy η hValueNonneg_21 hByIdentity_68 n hn1 hn₂ w sc sc' h k₀ hS hk₀ hSideHM hn' hT' hY' heImpl hByIdentity
      (hSE c₄ (by omega)) hSup hNeZeroMeasurableCondition q hq1Impl hq2Impl r N M' g realInProof_104 EsImpl computableInProof_144 E ρ o ε _ _ hr1 hrn hN hM' hPowEqBy_673 hPowIdentity_558 hTotalDegreeLeG
      hgr (by rw [← hT']; exact hScExp_4) (by rw [← hT']; exact hScInProof_30) (by rw [← hT']; exact hScInProof_32) hE0 hModularFormEqBy kInProof hTsupportEqBallSubsetBall hONonneg_2
      (by rw [← hT']; exact hOLePow) hε0 hMulLeOne_6 le_rfl le_rfl S₃ J
    have hkeyImpl : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hScInProof_61]) hMaxEqLeMaxRight_15
    have hmxImpl : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le hkeyImpl (mul_nonneg hMaxEqLeMaxRight_15 (add_nonneg (mul_nonneg (by linarith only [hMaxEqLeMaxRight_16]) hL) zero_le_one))
    have hBoundedDegreeMemUniv : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [hE1, hmxImpl, mul_nonneg hMaxEqLeMaxRight_15 hL, mul_nonneg hMaxEqLeMaxRight_15 hMaxEqLeMaxRight_16, hL, hMaxEqLeMaxRight_15]
    have hnum := hMaxInProof_6 x hKeyIdentity_2 η hValueNonneg_21 hByIdentity_68 n hn₁ hn₂ sc.T h q r N M' g k₀ realInProof_104 EsImpl E hTBound_2 (hTY.trans hSubmoduleDepMembership) listHeightLog
      hk₀ hSideHM hrn hN hM' hgr hEvalEqZero hq1Impl (by rw [← hT']; exact hScInProof_32) hBoundedDegreeMemUniv
    exact fun X hX => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (hScIdentity_20 X hX) le_rfl hnum le_rfl

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
