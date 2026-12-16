module

public import P.ResidueBoxFamilies.ProductApproximation.LogBound2
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.ResidueBoxFamilies.ParameterRegimes.XALeLog
public import P.ResidueBoxFamilies.BoxSideParameters.SideBound2
public import P.ResidueBoxFamilies.ParameterRegimes.ACondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PostCarrier

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

theorem sideBoundMax (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) (hF : ArtinLSeries.Filter.LogCondition_11) :
    RpowLeRpowOfExponentLeRpowOneTheory.ACondition := by
  obtain ⟨hSide_7, C₁, hA⟩ := sideBound_3 hH hT hF
  obtain ⟨hPowBound_160, C₃', hLogBound_122, hB⟩ := logBound_268 hH
  refine ⟨max hSide_7 hPowBound_160, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ hLe_68 hcp
  obtain ⟨hAddLeArithmetic_3, hPowEqLtOfLeOfNe, hMinBound⟩ := minBound_6 hβ₀ hLe_68
  have hExpPosIdentity : 0 < minInProof_7 β₀ := by linarith
  obtain ⟨C, hcomapImpl, hA1⟩ := hA ce (le_of_max_le_left hce) (minInProof_7 β₀) cp hExpPosIdentity hMinBound hcp
  have hcrImpl : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨InrInlCondition, subfieldInvFun, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ hLe_68 hcrImpl (by linarith)
  obtain ⟨cm, hcmImpl, hENNRealGt⟩ := powLeIco_2
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, InrInlCondition, by positivity, hcrImpl, ?_⟩
  intro ϑ C' A'' cg hValuePos_4
  obtain ⟨A₁, h₁, hA₁, hh₁, hB2⟩ := hB1 ϑ C' A'' cg hValuePos_4
  obtain ⟨A', h₀', hHnpos_5, hA2⟩ := hA1 ϑ A₁ hValuePos_4 hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left hHnpos_5, ?_⟩
  intro a
  obtain ⟨monotoneIterateOfIdLeAckLe, isAdicCompleteIdeal_2, hA3⟩ := hA2 a
  obtain ⟨botGt, cBImpl, frameInProof_3⟩ := hB2 (a + 2 + |monotoneIterateOfIdLeAckLe|)
  refine ⟨botGt, max isAdicCompleteIdeal_2 cBImpl, ?_⟩
  intro B
  obtain ⟨xA, frameInProof_4⟩ := hA3 B
  obtain ⟨aevalSubalgebraCoe, -, frameInProof_8⟩ := frameInProof_3 B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (RpowNonnegRpowAddTheory.xALeLog (xA := xA) (aevalSubalgebraCoe := aevalSubalgebraCoe) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) hValuePos_4 (lt_max_of_lt_left hHnpos_5 : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' hMulLeM_2 hmn hcard hIcoInclusion hcardHG_2 hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, differentiableOnEqExp, hHnpos_6, hPowIdentity_121, shortInProof_3, hSupportMembership_2, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have algebraMapInProof_165 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have hasDerivAtInProof_18 : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have hAddIdentity_16 : x ^ (-(a + 2 + |monotoneIterateOfIdLeAckLe|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg monotoneIterateOfIdLeAckLe])).trans hη₁
  have hLe_63 : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans hSupportMembership_2
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le hLe_68 2
  have hByIdentity_68 : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (hHnpos_6.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hHnpos_3 : C ≤ n := shortInProof_3.trans hn₁
  obtain ⟨hs1, hs2Impl, hEquivIdentity, hSBound_4⟩ := RpowNonnegRpowAddTheory.logBound_299 (n := (n : ℝ)) (l := Real.log x) hLeTransIdentity_3 (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, hs2Impl, ?_⟩
  obtain ⟨hr1, hHnpos_9⟩ := RpowNonnegRpowAddTheory.powLeMul_28 hcp hn1 hMulLeM_2 hmn (hHnpos_6.trans hn₁)
  have hr2Impl : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast hHnpos_9
  have hLogLeLx : 1 ≤ Real.log x := by linarith
  have hLogEqBy_134 : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ hLogLeLx (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, hEquivIdentity]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, hHnpos_7, hEqBound_3, heqs, hseq, hHnpos_8, hProjectiveVarietiesBound⟩ :=
    frameInProof_4 x hxA η hη₁ algebraMapInProof_165 n hn₁ hn₂ m hMulLeM_2 hmn Λ f e₀ _ hcard hIcoInclusion hcardHG_2 hfm hEquivIdentity hSBound_4 hLogEqBy_134
  haveI : Nonempty (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := RpowNonnegRpowAddTheory.cardLePow_44 (r := ⌊cp * m / 2⌋₊) hx2 hcard hHnpos_7 hmn hn1 hn₂
  have realInProof_36 : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ hLogLeLx (show 1 ≤ 3 by norm_num)
  have hLogEqBy_310 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left realInProof_36 hnpos.le, mul_le_mul_of_nonneg_right differentiableOnEqExp hnpos.le, hseq, hEquivIdentity]
  have hLogIdentity_404 : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have hLogIdentity_224 : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := hLogIdentity_404.trans hSBound_4
  obtain ⟨hHMInProof_3, M', realInProof_104, hM', hNM, h2h, hbEq_2, hW⟩ :=
    frameInProof_8 x hxB η hAddIdentity_16 hasDerivAtInProof_18 n hn₁ hn₂ ⌊cp * m / 2⌋₊ (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (matrixInProof_353 (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 hr2Impl hΦ hG' hLogEqBy_310 hLogIdentity_224 hEqBound_3 hHnpos_8
  have hPowEqBy_641 : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ hcrImpl).1 (hPowIdentity_121.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, topEqMatrix_2 (minInProof_7 β₀) ⌊cp * m / 2⌋₊ hHMInProof_3, M', rangeFilter_10 η (minInProof_7 β₀) ⌊cp * m / 2⌋₊ hHMInProof_3,
    logInProof_87 η (minInProof_7 β₀), realInProof_104, hr1, hr2Impl, ?_, hM', hNM, fun t k => rangeFilterLeR_2 _ _ _ _ t k,
    rangeFilter_30 hValueNonneg_21 hExpPosIdentity.le hMinBound, logNonneg_61 hValueNonneg_21 hMinBound, logLogNonneg_4 hValueNonneg_21 hByIdentity_68 hExpPosIdentity.le hMinBound,
    fun t k hk => logNonneg_58 hValueNonneg_21 hExpPosIdentity.le hPowEqLtOfLeOfNe hMinBound t k hk, ?_, hbEq_2, ?_⟩
  · unfold topEqMatrix_2
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := hENNRealGt hβ₀ hLe_68 hValueNonneg_21 hLe_63 hPowEqBy_641 h2h
  intro w sc h E ρ o ε lo U δ hS hMulIdentity_26
  have hSA : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce isAdicCompleteIdeal_2 B x sc h := leTransMaxBound hx1 (le_max_left _ _) hS
  have hSB : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce cBImpl B x sc h := leTransMaxBound hx1 (le_max_right _ _) hS
  obtain ⟨hLogBound_53, hW2Impl⟩ := hW w sc h hSB hMulIdentity_26
  refine ⟨hLogBound_53, ?_⟩
  intro hE0 hAddBound_21 hρ hlo hU hε ho hδ hL
  subst hlo
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowEqPolynomial : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl _
  have hL' := RpowNonnegRpowAddTheory.mvPolynomialMono_2 (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have polynomialInProof_120 : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le hLeTransIdentity_3 (neg_le_neg (le_max_left _ _))
  have hMvPolynomialDistinct : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, valuationAlgebraMap_5⟩ := hProjectiveVarietiesBound w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA hMulIdentity_26 hE0 hAddBound_21 hρ le_rfl (by linarith)
    (Real.rpow_nonneg hT0Impl _) le_rfl (Real.rpow_nonneg hnpos.le _) polynomialInProof_120 (Real.rpow_nonneg hx0.le _) hMvPolynomialDistinct hL'
  have hLe_104 : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have hPowIdentity_569 : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hMaxEqBy_11 : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := RpowNonnegRpowAddTheory.addBound_113 hLeTransIdentity_3 hHnpos_3 (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [hMulIdentity_26]]
  intro S valuationAlgebraMap_5
  exact hW2Impl E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ hE0 hAddBound_21 le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) hLe_104 hPowIdentity_569 hζ hMaxEqBy_11 valuationAlgebraMap_5

end ArtinLSeries.CutOutInWeightImpl.PostCarrier
