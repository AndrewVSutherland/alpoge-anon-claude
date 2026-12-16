module

public import P.ResidueBoxProfiles.RampProfileBounds.MinBound
public import P.ResidueBoxFamilies.ProductApproximation.InlAbsurd
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.ProductApproximation.ExpLePow
public import P.ResidueBoxFamilies.ProductApproximation.ExistsCardLog
public import P.ResidueBoxFamilies.ProductApproximation.LogBound4
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.RationalPointProperty.Mono
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.ProductApproximation.LogBound
public import P.ResidueBoxFamilies.ProductApproximation.SqrtBound3
public import P.ResidueBoxFamilies.ProductApproximation.SqrtBound6
public import P.ResidueBoxFamilies.ProductApproximation.ExceptionalLeLogHeight
public import P.ResidueBoxFamilies.ProductApproximation.LogBound3
public import P.ResidueBoxFamilies.ProductApproximation.RpowLeRpowOfExponentLeRpowNonneg
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxProfiles.RampProfileBounds.MeasurableBddAbove

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PostCarrier

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

set_option maxHeartbeats 800000 in
theorem logBound_268 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∀ β₀ cr logBound_706 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < logBound_706 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ logBound_706 * n →
    ∃ (h₀ M' realInProof_104 : ℕ), 1 ≤ M' ∧ ((topEqMatrix_2 (minInProof_7 β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((realInProof_104 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((realInProof_104 : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ aInProof_5 : ℝ)
        (S : NeZeroMatrixToNNRealData w sc h η (minInProof_7 β₀) r Φ (2 ^ eq) (2 ^ eq₁) finiteIndexInProof_18 ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), NeZeroFamZModCellData w sc (2 ^ eq) ((finiteIndexInProof_18 α).of_applyInProof h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          logBound_706 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (logBound_706 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) → aInProof_5 ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        CondSuccCondition S.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (aInProof_5 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (MvPolynomialMatrixCarrier_2 w sc h η r (Λ := Fin (topEqMatrix_2 (minInProof_7 β₀) r h₀) × Fin M')
          (fun α => rangeFilter_10 η (minInProof_7 β₀) r h₀ α.1) (fun s => realInProof_104 + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨hScInProof_38, hSubringCondition_2, hP⟩ := SubringCondition_2.expLePow_22 hH
  obtain ⟨hSubringCondition_3, hSubringCondition, IsDomainHenselianLocalRingCondition, extInProof_5, hL⟩ := SubringCondition_2.existsCardLog hH
  obtain ⟨hSubringConditionPowBound, hF⟩ := SubringCondition_2.powBoundInProof_55 (max hSubringCondition_2 hSubringCondition + 10 ^ 8)
  refine ⟨max hScInProof_38 (max hSubringCondition_3 hSubringConditionPowBound), 3, by norm_num, fun ce hce β₀ cr logBound_706 hβ₀ hLe_68 hcrImpl hValuePos_48 => ?_⟩
  have hLeTransIdentity_127 : hScInProof_38 ≤ ce := le_trans (le_max_left _ _) hce
  have hLeTransIdentity_142 : hSubringCondition_3 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have hLeTransIdentity_143 : hSubringConditionPowBound ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < minInProof_7 β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, countablePolynomial, scaleInProof_5, hP'⟩ := hP ce hLeTransIdentity_127 (minInProof_7 β₀) logBound_706 hβ hValuePos_48
  obtain ⟨algebraMapInProof, hL'⟩ := hL ce hLeTransIdentity_142
  obtain ⟨cF, hF'⟩ := hF ce hLeTransIdentity_143
  refine ⟨IsDomainHenselianLocalRingCondition * (CP + 1), by positivity, fun ϑ C' A'' cg hValuePos_4 => ?_⟩
  set K : ℕ := max hSubringCondition_2 hSubringCondition + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have frameInProof_4 : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max countablePolynomial (max (algebraMapInProof * 2100) (max cF cg)) + 1 with hcSImpl
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨hSubringConditionLogBound, hSliceEqHmemS, hS⟩ := SubringCondition_2.logBound_198 K cS ϑ (100 * (6 * A + 8)) B hValuePos_4
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := minInProof_7 β₀ with hAddIdentity_9
  have hLe_141 : β ≤ 1 / 500 := min_le_right _ _
  have hMinLeLeftIdentity_11 : β ≤ β₀ / 3 := min_le_left _ _
  have hcP : countablePolynomial ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have hAlgebraMapLeT : algebraMapInProof * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hLeMaxLeftIdentity_7 : hSubringCondition_2 ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hLeMaxRightIdentity_33 : hSubringCondition ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + logBound_706 + CP + |a| + A + 1) with expInProof_162
  obtain ⟨x₁, hx₁, hN⟩ := IsLittleOLogRpowRpowAtTopCeilTheory.oneLeLog_23 Λ ϑ (10 ^ 4 * (CP + 1)) hValuePos_4
  refine ⟨max (max hSubringConditionLogBound x₁) 1, le_max_right _ _, fun x hx η hη existsCongr n hn hn' r Φ _ _ _ finiteIndexInProof_18 eq eq₁ G'
    hSideHM_2 hrn hΦ hG' heq heq' hEqBound_3 realInProof_159 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : hSubringConditionLogBound ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨hPowEqPowLePowRight_25, hArithmeticFunctionIdentity, hAInProof_21, xleInProof_2, hAInProof_19⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have hSubfieldMembership : 0 < 1 / β := one_div_pos.mpr hβ
  have distInProof_14 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have hPowEqPowBound_3 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have hMaxEqLeMaxRight_5 := abs_nonneg C'
  have ha0 := abs_nonneg a
  have realInProof_47 : 10 ^ 6 / β₀ ≤ Λ := by
    rw [expInProof_162]; linarith only [distInProof_14, hB0, hMaxEqLeMaxRight_5, ha0, hValuePos_48, scaleInProof_5, frameInProof_4]
  have finrankInProof_24 : 10 ^ 4 / β ≤ Λ := by
    rw [expInProof_162]; linarith only [hPowEqPowBound_3, hB0, hMaxEqLeMaxRight_5, ha0, hValuePos_48, scaleInProof_5, frameInProof_4]
  have hCardEqBy_44 : 10 ^ 4 * (|B| + |C'| + logBound_706 + CP + |a| + A + 1) ≤ Λ := by
    rw [expInProof_162]; linarith only [distInProof_14, hPowEqPowBound_3]
  have hPowEqBy_465 : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + logBound_706 + CP + |a| + A + 1) ≤ Λ := by
    rw [expInProof_162]; linarith only [hPowEqPowBound_3]
  have hDivPosIdentity_11 : 0 < 300 / β := div_pos (by norm_num) hβ
  have hL0Impl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have frameInProof_5 : 10 ^ 4 ≤ Real.log x := by linarith only [hArithmeticFunctionIdentity, hCardEqBy_44, hB0, hMaxEqLeMaxRight_5, ha0, hValuePos_48, scaleInProof_5, frameInProof_4]
  have hPowLeX_3 : 10 ^ 4 ≤ x := by linarith only [hPowEqPowLePowRight_25, hCardEqBy_44, hB0, hMaxEqLeMaxRight_5, ha0, hValuePos_48, scaleInProof_5, frameInProof_4]
  have hPL : 3 * |B| + |C'| + logBound_706 + 300 / β + 30 ≤ Real.log x := by
    have hExpIdentity_11 : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [hArithmeticFunctionIdentity, hPowEqBy_465, hExpIdentity_11, hB0, hMaxEqLeMaxRight_5, ha0, hValuePos_48, scaleInProof_5, frameInProof_4]
  have hOneStrictBound_6 : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, finrankInProof_24, hPowEqPowLePowRight_25]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have hPowIdentity_597 : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have hPowIdentity_474 : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have frameInProof_14 : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have h6Impl := pow_nonneg hL0Impl 6
    nlinarith only [h1, hAInProof_19, h6Impl, scaleInProof_5]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have hLeTransIdentity : 10 ^ 4 ≤ (n : ℝ) := by linarith only [hAInProof_21, hn, hCardEqBy_44, hB0, hMaxEqLeMaxRight_5, ha0, hValuePos_48, scaleInProof_5, frameInProof_4]
  have hFinrankLinearMap : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hLeTransIdentity_8 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ 60 * n / β + 1 := (IsLittleOLogRpowRpowAtTopCeilTheory.zModValuationSubring hβ hLe_141 hPowLeX_3 hOneStrictBound_6 hnx hFinrankLinearMap).1
  have hPowIdentity_618 : (artinLSeriesCutOutInWeight β r : ℝ) + 1 ≤ x ^ 2 := (IsLittleOLogRpowRpowAtTopCeilTheory.zModValuationSubring hβ hLe_141 hPowLeX_3 hOneStrictBound_6 hnx hFinrankLinearMap).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [hFinrankLinearMap, hnx, hPowLeX_3]
  have latticeInProof_18 : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0Impl)
  obtain ⟨k, hk1Impl, hk2Impl⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with hFinitePlace_23
  have hRpowNonnegIdentity_4 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with hOneBound_54
  have hSingleIdentity_5 : x ≤ Θ := hPowIdentity_474 b (by linarith only [ha0, frameInProof_4])
  have hPowEqLeTrans_110 : 10 ^ 4 ≤ Θ := le_trans hPowLeX_3 hSingleIdentity_5
  have hZeroLtIffIdentity : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith only [hPowEqLeTrans_110]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [hk1Impl]
  have hPowEqOneLePow_49 : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := IsLittleOLogRpowRpowAtTopCeilTheory.mulBoundInProof_236 (one_le_pow₀ hOneStrictBound_2)
  have hPowEqOneLePow_75 : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := IsLittleOLogRpowRpowAtTopCeilTheory.mulBoundInProof_236 (one_le_pow₀ (one_le_pow₀ hOneStrictBound_2))
  have hPowEqOneLePow_69 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := IsLittleOLogRpowRpowAtTopCeilTheory.mulBoundInProof_236 (one_le_pow₀ (one_le_pow₀ hOneStrictBound_2))
  have hCardIdentity_108 : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos hZeroLtIffIdentity _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos hZeroLtIffIdentity _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos hZeroLtIffIdentity _) _))
  have hCardIdentity_176 : ((topEqMatrix_2 β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    IsLittleOLogRpowRpowAtTopCeilTheory.powBoundInProof_545 (w := artinLSeriesCutOutInWeight β r) (c := Fintype.card Φ) hPowLeX_3 (by linarith only [frameInProof_4]) hFinitePlace_23
      (by linarith only [ha0, frameInProof_4, hA₁]) hPowIdentity_618 h2h latticeInProof_18 hPowEqOneLePow_49 hPowEqOneLePow_75 hPowEqOneLePow_69
  have hPowEqBy_353 : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := hPowIdentity_474 (2 * A + 2) (by linarith only [frameInProof_4]); linarith only [this, hk2Impl, realInProof_47, hPowEqPowLePowRight_25]
  have hLogIdentity_317 : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    IsLittleOLogRpowRpowAtTopCeilTheory.addLeLog (by linarith only [hPL, hB0, hValuePos_48, hDivPosIdentity_11]) (by linarith only [frameInProof_5]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, hCardIdentity_108, hCardIdentity_176, hPowEqBy_353, hLogIdentity_317, fun w sc h hSe hn0Impl => ?_⟩
  subst hn0Impl
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [hTBound_2])).trans hSe.hPowLeH
  have listHeightLog : (0 : ℝ) < h := by linarith only [hh1Impl]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [frameInProof_4, hA₁]
  have hAddEqFrame : A₁ + 2 ≤ b := by linarith only [ha0, frameInProof_4, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, frameInProof_4, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max hSubringCondition_2 hSubringCondition))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, frameInProof_4, hA₁]
  have hKBound_6 : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    existsCongr.trans (hmono _ _ (by linarith only [frameInProof_4]))
  have hW : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardEqBy_109 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact IsLittleOLogRpowRpowAtTopCeilTheory.finrankLeNcard hPowLeX_3 latticeInProof_18 hr1 hPowIdentity_618 (by linarith only [frameInProof_4, hA₁])
  obtain ⟨hSt, hNatDegreeNeCastNeZero⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (SubringOrderExponentTestData Φ β r))
    hxS hSe hn hn' hb₀ hAddEqFrame hab hη hKBound_6 hCardEqBy_109
  obtain ⟨hByIdentity, heF, intermediateFieldInProof_131, hMulEqLeSelfPow_2, hLtOfMulLtMulLeft, hMaxEqBy_2, hCardLeR, hAInProof_18, hPowBound_100, hAInProof_22⟩ :=
    hF' hx1 (SubringCondition_2.MetricSpaceCountablePolynomialDep.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [hLeTransIdentity])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with logInProof_186
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with hOneBound_23
  set δ' : ℝ := x ^ (-(A₁ / 4)) with hLe_2
  refine ⟨?_, fun E D R o ν U δ δ₁ aInProof_5 S ζ hE0 hE hD hR ho hν hU hU' hδ hδ₁ hζ hMaxEqBy_11 argumentInProof_6 => ?_⟩
  · exact IsLittleOLogRpowRpowAtTopCeilTheory.logBound_360 hrn hLeTransIdentity hTBound_2 (Real.log_le_log (by linarith only [hTBound_2]) intermediateFieldInProof_131) hcg.le hSt.hLogBound_8
  set maxInProof_137 : ℝ := max aInProof_5 0 with maxInProof_130
  obtain ⟨S', hS'⟩ := ArtinLSeries.Base.NeZeroMatrixToNNRealData.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have hFamEqBy_4 : CondSuccCondition S'.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (maxInProof_137 * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (argumentInProof_6 X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have hPowBound_101 : η ≤ x⁻¹ := by
    refine existsCongr.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, frameInProof_4, hA₁])
  have levelInProof_20 : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [hPowLeX_3])
  have hOneBound_22 : η ≤ 1 := by linarith only [hPowBound_101, levelInProof_20]
  have hLe_63 : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (finrankInProof_24.trans hPowEqPowLePowRight_25)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact hPowBound_101.trans h2
  have hFinrankIdentity_2 : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos hcrImpl (by linarith only [hLeTransIdentity])) hSideHM_2
    have : 0 < r := by exact_mod_cast h1
    omega
  have hByIdentity_515 : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hValueNonneg_21.le
    rw [Real.log_rpow hx0]; nlinarith only [hL0Impl, frameInProof_4, hA₁]
  have hCutOutInWeightIdentity_2 : CutOutInWeightImpl.PowBoundAddBoundLamSqLeData h η β r k₀ := ⟨listHeightLog, hβ, by linarith only [hLe_141], hValueNonneg_21, hLe_63, hFinrankIdentity_2, hByIdentity_515⟩
  have hxA : x ≤ x ^ (A₁ + 2) := hPowIdentity_474 _ (by linarith only [frameInProof_4, hA₁])
  have hPowEqFrame : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [frameInProof_4, hA₁])
  have hPowIdentity_434 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [hPowIdentity_618, hPowEqFrame]
  have hPowEqBy_648 : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, finrankInProof_24, hPowEqPowLePowRight_25, hxA]
  have hExpIdentity_109 : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    AbsRpowLeAbsRpowSubOneLtFloorTheory.expLePow_12 (by linarith only [hPowLeX_3]) (by linarith only [frameInProof_4, hA₁]) hValueNonneg_21 hOneBound_22
  have hCardIdentity_109 : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [hOneBound_23]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hByIdentity_352 : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [hCardIdentity_109]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have hPowEqBy_378 : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [hCardIdentity_109]; exact mul_le_mul latticeInProof_18 hr1 (by positivity) (hxr _)
  have hSqrtEqSqrtBound : x * Real.sqrt M₀ ≤ Θ := IsLittleOLogRpowRpowAtTopCeilTheory.sqrtBound_4 hPowLeX_3 hByIdentity_352 hPowEqBy_378 (by linarith only [frameInProof_4, hA₁])
  have hPowEqCastNonneg_4 : (eq : ℝ) ≤ x ^ 2 := IsLittleOLogRpowRpowAtTopCeilTheory.qLePow_2 (by linarith only [frameInProof_5]) frameInProof_14 (Nat.cast_nonneg _) hnx heq'
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have algebraMapInProof_162 : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hLogIdentity_3).trans hPowEqCastNonneg_4
  have hLogIdentity_374 : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := algebraMapInProof_162.trans hPowEqFrame
  have hPowBoundIdentity_16 : δ' ≤ 1 / 100 := IsLittleOLogRpowRpowAtTopCeilTheory.powBoundInProof_391 (by linarith only [hPowLeX_3]) (by linarith only [frameInProof_4, hA₁])
  have hByIdentity_446 : maxInProof_137 ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := IsLittleOLogRpowRpowAtTopCeilTheory.powBoundInProof_391 (by linarith only [hLeTransIdentity]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := IsLittleOLogRpowRpowAtTopCeilTheory.powBoundInProof_391 (by linarith only [hPowLeX_3]) (by linarith only [frameInProof_4, hA₁])
    exact max_le (by linarith only [hMaxEqBy_11, hnr, hx3]) zero_le_one
  have hValueNonneg_64 : ∀ α, 0 ≤ MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => NSideTheory.valueNonneg_26 _ hValueNonneg_21.le _ _ _
  have hExpEqBy_29 := IsLittleOLogRpowRpowAtTopCeilTheory.artinLSeriesLeCard finiteIndexInProof_18 (fun α j k => (S.hLe_24 α j k).trans (CeilNonnegToNNRealEqZeroTheory.oneBound_51 _ _ _ _ _ _))
    (c := 1.9) hValueNonneg_21 hOneBound_22 (by norm_num) (by norm_num) (hFinrankLinearMap.trans hnx)
  have hS0 : 0 ≤ ∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => hValueNonneg_64 α
  have hValueNonneg_34 : 5 + 2 * logBound_706 ≤ x := by linarith only [hCardEqBy_44, hPowEqPowLePowRight_25, hB0, hMaxEqLeMaxRight_5, ha0, scaleInProof_5, frameInProof_4, hValuePos_48]
  have hAddEqFrame_2 : 5 + 2 * CP ≤ x := by linarith only [hCardEqBy_44, hPowEqPowLePowRight_25, hB0, hMaxEqLeMaxRight_5, ha0, scaleInProof_5, frameInProof_4, hValuePos_48]
  have hMatrixNonneg_7 : 0 ≤ h * (∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      logBound_706 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg listHeightLog.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg hValuePos_48.le listHeightLog.le) (Nat.cast_nonneg _)) (by positivity))
  have hMatrixLog : h * (∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      logBound_706 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact MulNonnegPowLePowLeftTheory.exceptionalLeLogHeight hx1 listHeightLog.le hValuePos_48.le hS0 hExpEqBy_29 hPowEqBy_378 (by positivity) algebraMapInProof_162 hE0 hE hnx hValueNonneg_34
      (IsLittleOLogRpowRpowAtTopCeilTheory.addLeM hPowLeX_3 (by linarith only [frameInProof_4, hA₁]))
  obtain ⟨hLogBoundFrame, hLogBoundFrame_2, hLogBoundFrame_3⟩ := LeSubOfAddLeOneSubInvLeLogOfPosTheory.logBound_13 (Y := sc.Y) (w := artinLSeriesCutOutInWeight β r) hβ hValuePos_48 hPL frameInProof_5 hn1 hrn hLeTransIdentity_8
    hG'' heq hEqBound_3 realInProof_159 hSe.hLogBound_5
  have hMulEqSubLe : eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hEqBound_3)
  obtain ⟨hSqrtBound_17, hSqrtBound_15, hSqrtBound_16, hSqrtBound_18⟩ := XleRpowZeroTheory.sqrtBound_14 (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (aInProof_5 := maxInProof_137) (eq := eq) (eA := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n) frameInProof_4 hA₁
    (by nlinarith only [hKA, frameInProof_4, hA₁]) (by nlinarith only [hKA, frameInProof_4, hA₁]) scaleInProof_5 hPowLeX_3 hValueNonneg_21 existsCongr hn1 hnx hL0Impl frameInProof_14
    (xleInProof_2.trans hn) heq' hMulEqSubLe hk2Impl h2h (le_max_right _ _)
    (max_le hMaxEqBy_11 (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨hHP_23⟩ := hP' (carrierInProof_13 := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (SubringCondition_2.MetricSpaceCountablePolynomialDep.mono hx1 hcP hLeMaxLeftIdentity_7 le_rfl hSt) hCutOutInWeightIdentity_2 hPowIdentity_434 hPowEqBy_648 hExpIdentity_109 S' ζ hζ hFamEqBy_4 hU hU'
    (by positivity) hSqrtEqSqrtBound (Real.rpow_nonneg (by linarith only [hTBound_2]) _) le_rfl hrn hLogIdentity_374
    (Real.rpow_nonneg hx0.le _) hPowBoundIdentity_16 (Real.rpow_nonneg hx0.le _) hPowBoundIdentity_16 (le_max_right _ _) hByIdentity_446 hE0 hE
    hMatrixNonneg_7 hMatrixLog le_rfl (Real.sqrt_nonneg _) le_rfl hEqBound_3 realInProof_159 hLogBoundFrame hSqrtBound_17
  set eA : ℕ := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n with germInProof_15
  have hCardIdentity_91 : (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) : ℝ) = Fintype.card (SubringOrderExponentTestData Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hZModEqBy_3 : (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [hCardIdentity_91]
    calc (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul hCardEqBy_109 hPowEqOneLePow_49 (Nat.cast_nonneg _) hRpowNonnegIdentity_4
      _ = 2 * Θ ^ 451 := by ring
  have hCeilPosIdentity_6 : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos hZeroLtIffIdentity _)
  have hPowEqLeCeil_12 : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have hPowEqLeCeil_15 : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have hPowEqBy_369 : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [hPowEqLeTrans_110, pow_nonneg hRpowNonnegIdentity_4 451]
  have hCardIdentity_128 : (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    hZModEqBy_3.trans (hPowEqBy_369.trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)))
  have hSubringConditionAlgebraMap : SubringCondition_2.MetricSpaceCountablePolynomialDep ce algebraMapInProof hSubringCondition B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂)) :=
    SubringCondition_2.MetricSpaceCountablePolynomialDep.pow hx1 (by norm_num) hCardIdentity_128 (SubringCondition_2.MetricSpaceCountablePolynomialDep.mono hx1 hAlgebraMapLeT hLeMaxRightIdentity_33 le_rfl hSt)
  have hPowIdentity_873 : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast hMulEqSubLe : (eA : ℝ) ≤ eq).trans hPowEqCastNonneg_4
  obtain ⟨hFrame_95, hFrame_121⟩ := IsLittleOLogRpowRpowAtTopCeilTheory.subInProof_61 (b := b) hPowLeX_3 (by linarith only [frameInProof_4]) (by linarith only [ha0, frameInProof_4, hA₁])
    h2h hk2Impl (hFinrankLinearMap.trans hnx) hPowIdentity_873
  have hLogEqLeTrans : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos listHeightLog (by linarith only [hTBound_2]))]
    nlinarith only [Real.exp_one_lt_d9, hh1Impl, hTBound_2]
  have hLogIdentity_386 : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    AbsRpowLeAbsRpowSubOneLtFloorTheory.factorialBoundPolynomialIdentityLe hk1Impl frameInProof_4 (by linarith only [frameInProof_5]) hLogEqLeTrans hNatDegreeNeCastNeZero
  have hPowEqBy_534 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [hPowEqLeTrans_110]) (le_self_pow₀ hOneStrictBound_2 (by norm_num))
    rw [pow_succ]; nlinarith only [hPowEqOneLePow_75, hY, pow_nonneg (pow_nonneg hRpowNonnegIdentity_4 2100) 300]
  obtain ⟨hSqrtBoundLeAddLeft, hSqrtBoundLeAddLeft_3, hSqrtBoundLeAddLeft_2⟩ := HKRpowAddTheory.sqrtBound_40 hPowEqLeTrans_110 hTBound_2 (Nat.le_add_left _ _) hPowBound_100 hPowEqOneLePow_75 hPowEqOneLePow_69
  have hLogIdentity_229 : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    AbsRpowLeAbsRpowSubOneLtFloorTheory.logBound_22 hTBound_2 intermediateFieldInProof_131 (by linarith only [frameInProof_5]) frameInProof_4 hNatDegreeNeCastNeZero
  have hLogIdentity_259 : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right hPowIdentity_873 (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) hLogIdentity_3).trans hPowEqFrame)
  have hFinitePlaceIdentity_12 : ∀ p : SubringOrderExponentTestData Φ β r × Fin N₂, 0 ≤ MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η) :=
    fun p => NSideTheory.valueNonneg_26 _ hValueNonneg_21.le _ _ _
  have hSumNonnegIdentity_8 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hFinitePlaceIdentity_12 p
  have hExpIdentity_21 := IsLittleOLogRpowRpowAtTopCeilTheory.artinLSeriesLeCard (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1)
    (fun p j k => (PermCondition.ltSuccIffIsLt listHeightLog hValueNonneg_21 hβ (by linarith only [hLe_141]) hFinrankIdentity_2 hByIdentity_515 p.1).2.1 j k)
    (c := 1.8) hValueNonneg_21 hOneBound_22 (by norm_num) (by norm_num) (hFinrankLinearMap.trans hnx)
  have hMulNeNeZero : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have hqA : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hLogIdentity_3).trans hPowIdentity_873
  have hMatrixEqLog_2 : h * (∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine MulNonnegPowLePowLeftTheory.exceptionalLeLogHeight hx1 listHeightLog.le (by linarith only [scaleInProof_5]) hSumNonnegIdentity_8 hExpIdentity_21 hZModEqBy_3 hMulNeNeZero hqA hE0 hE hnx hAddEqFrame_2 ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, frameInProof_4, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [hPowEqLeTrans_110, pow_nonneg hRpowNonnegIdentity_4 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hMatrixNonneg_6 : 0 ≤ h * (∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg listHeightLog.le hSumNonnegIdentity_8) hMulNeNeZero)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [scaleInProof_5]) listHeightLog.le) (Nat.cast_nonneg _)) (by positivity))
  have hPowIdentity_577 : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg hRpowNonnegIdentity_4 _) (add_nonneg (Real.rpow_nonneg (by linarith only [hTBound_2]) _)
      (Real.rpow_nonneg (by linarith only [hTBound_2]) _))
  have hPowEqMulNonneg_27 : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [scaleInProof_5]) (by positivity)
  have hMatrixEqLog_3 : h * (∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η)) *
      (eA * Real.log 2) + h * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨hHLInProof_4⟩ := hL' (carrierInProof_13 := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (realInProof_104 := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 hSubringConditionAlgebraMap hCutOutInWeightIdentity_2 hrn hCeilPosIdentity_6 hFrame_95 hFrame_121 hLogIdentity_386
    hPowEqLeCeil_12 hPowEqBy_534 hPowEqLeCeil_15 hSqrtBoundLeAddLeft hLogIdentity_229 hLogBoundFrame_2 hLogBoundFrame_3 hLogIdentity_259 (by omega) (pow_nonneg hRpowNonnegIdentity_4 _) le_rfl hMatrixNonneg_6 hMatrixEqLog_2
    hPowIdentity_577 hSqrtBoundLeAddLeft_3 hPowEqMulNonneg_27 hMatrixEqLog_3 (Real.sqrt_nonneg _) hSqrtBound_15 hSqrtBound_16 hHP_23
  have hAInProof_13 := IsLittleOLogRpowRpowAtTopCeilTheory.evalLeRange (by linarith only [extInProof_5]) (by linarith only [scaleInProof_5]) hE0
    (by linarith only [hLeTransIdentity] : (3 : ℝ) ≤ sc.n)
  have hSqrt_31 : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := hSqrtBound_18.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have hMatrixMatrix : FilterExpCondition.matrixMatrix_3 h η r
      (fun α : Fin (topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => rangeFilter_10 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (IsDomainHenselianLocalRingCondition * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      FilterExpCondition.matrixMatrix_3 h η r
      (fun α : Fin (topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => rangeFilter_10 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (IsDomainHenselianLocalRingCondition * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold FilterExpCondition.matrixMatrix_3
    have := mul_le_mul_of_nonneg_left hAInProof_13 (mul_nonneg listHeightLog.le (Nat.cast_nonneg (Fintype.card
      ((Fin (topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := mvPolynomialInProof_2.mono hMatrixMatrix le_rfl hSqrtBoundLeAddLeft_2 hSqrt_31 hHLInProof_4
  exact ⟨s'⟩

end ArtinLSeries.CutOutInWeightImpl.PostCarrier
