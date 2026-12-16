module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.SubmoduleValuationSubring
public import P.ResidueBoxProfiles.RationalPointProperty.RationalPointSetoid2
public import P.RationalPointApproximation.FamilyOperations.DataLeLog
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist2
public import P.ResidueBoxProfiles.RationalPointProperty.MulLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroMatrixCondition_5 : Prop :=
  ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ} {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ResidueFamilyEstimates.TendstoNhdsCondition sc → 1 ≤ h →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → 1 ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ → artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    RationalPointInProof (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (R₀ / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + C * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39 + 1))
      ((∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + C * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + C * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * S₁ ^ 6 * Real.log mvPolynomialIdeal_2)
      (C * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39 + 1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)))

theorem artinLSeriesCutOutInWeight_8 : NeZeroMatrixCondition_5 := by
  obtain ⟨subringMvPolynomial_2, hCf⟩ := AbsZeroCoeInjectiveTheory.dataLeLog
  refine ⟨10 ^ 40 * (|subringMvPolynomial_2| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z R₀ hnum _ hh1Impl s _ _
    hAddLeFoldl hlq hz1Impl hR₀ _ hS₁ hDS hR0Impl hONonneg_2
  have hPowEqAbsNonneg : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|subringMvPolynomial_2| + 1) := by linarith [abs_nonneg subringMvPolynomial_2]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|subringMvPolynomial_2| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.hOneLeR
  have hFinrankIdentity_2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hCastNonnegIdentity_10 : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) := Nat.cast_nonneg _
  have algebraMapInProof_151 : (2 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by unfold artinLSeriesCutOutInWeight_2; push_cast; linarith
  have ha : 7 / 5 ≤ artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; linarith
  have ht1Impl : 1 ≤ artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have := mul_le_mul ha algebraMapInProof_151 (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have httImpl : (1 : ℝ≥0) ≤ Real.toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using ht1Impl
  have hδ1 := hAddLeFoldl.hOneBound
  have hPowEqPowPos_12 := hAddLeFoldl.hPowBound_6
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hAddLeFoldl.hLe_9
  have hLogEqLogNonneg_37 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_82 : 0 ≤ Real.log mvPolynomialIdeal_2 := Real.log_nonneg (by linarith [hAddLeFoldl.hPowLeS])
  have inlInr : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have hA0Impl := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have hClosedBallMembership : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg hA0Impl hLogEqLogNonneg_37
  have hB1 : 1 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hPolynomialGtAlgebraMap : 0 ≤ ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, hw2Impl, hσ1, ballInProof_13, realInProof_79, hRS, indepInProof_39, hderivLift, hAddBound_26⟩ := MulSelfLeMulSelfLogSqrtTheory.addLeLog_20 hPowEqAbsNonneg algebraMapInProof_151 hCastNonnegIdentity_10 inlInr hz1Impl hR0Impl hPolynomialGtAlgebraMap
    (MulSelfLeMulSelfLogSqrtTheory.sumLeAdd β r) hAddLeFoldl hS₁ hDS
  have hCardEqBy_6 := CoeUnionCoeImageTheory.rationalPointValuationSubring (β := β) hAddLeFoldl hw1 hw2Impl s.rat
  have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤
      Real.sqrt (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (SubringOrderExponentTestData Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (artinLSeriesCutOutInWeight β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (artinLSeriesCutOutInWeight β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have reflInProof_9 : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg inlInr (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) reflInProof_9)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg inlInr (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1))
    linarith
  have hValueNeZero_21 := fun i : Fin 3 =>
    CoeInvBoxTheory.rationalPointSetoid hAddLeFoldl (some (onePointZMod_3 i)) q' hr1 hσ1 ballInProof_13 hH realInProof_79 hRS indepInProof_39 hderivLift hCardEqBy_6
  by_cases hX : ∃ X₀ : MixedSampleSpace → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q'), IsUniformLocal X₀
  swap
  · intro X hXLeExp
    exact absurd ⟨X, hXLeExp⟩ hX
  obtain ⟨X₀, hValuationIdentity_3⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨mvPolynomialInProof_7, hz, hfin, hDz, hdist, hPolynomialMembership⟩ := FamilyOperations.supportMonomialLeDist_3 (k := 3) (by norm_num) injectiveInProof_13 httImpl
    (R₀ := R₀) hValueNeZero_21 (by
      rw [htc]
      linarith [MulSelfLeMulSelfLogSqrtTheory.addBound_283 (R := R) ht1Impl hPowEqAbsNonneg hCastNonnegIdentity_10 hX1 hB1 hONonneg_2 hδ1 (by linarith) hAddBound_26 hR₀]) X₀ hValuationIdentity_3
  have hcp : GcdCondition onePointZMod_3 ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [onePointZMod_3]⟩
  have hJImpl : 0 ≤ artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * (10 ^ 40 * (|subringMvPolynomial_2| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) +
      10 ^ 40 * (|subringMvPolynomial_2| + 1) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have hAddEqBy_16 : (2 : ℝ) ≤ R₀ := by linarith
  have hNode : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w injectiveInProof_13 mvPolynomialInProof_7 R₀ hz hfin (by norm_num) hNode 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [onePointZMod_3]) (fun v => by fin_cases v <;> simp [onePointZMod_3])
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * ν +
      (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39 + 6 * realInProof_39)) + 4 := ⟨_, rfl⟩
  have realInProof_32 : 0 ≤ ν := le_trans (by unfold submoduleInProof_46; split_ifs; exacts [dist_nonneg, le_rfl]) s.filterLeB
  have hnz : ∀ v, dist (mvPolynomialInProof_7 v) 0 ≤ M := by
    intro v
    have h1 : dist (mvPolynomialInProof_7 v) (_ • (setoidInProof (β := β) (some (onePointZMod_3 v)) q' (valuationSubringInProof_9 (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := RadialMetricAction.dist_smul_smul_eq_abs_sub (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))) 0
      ((setoidInProof (β := β) (some (onePointZMod_3 v)) q' (valuationSubringInProof_9 (β := β) s.y)).Y X₀)
    rw [RadialMetricAction.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have h6Impl : submoduleInProof_46 (setoidInProof (β := β) (some (onePointZMod_3 v)) q' (valuationSubringInProof_9 (β := β) s.y)) =
        dist ((setoidInProof (β := β) (some (onePointZMod_3 v)) q' (valuationSubringInProof_9 (β := β) s.y)).Y X₀) 0 := submoduleIdentity_5 _ X₀ hValuationIdentity_3
    have h3 : submoduleInProof_46 (setoidInProof (β := β) (some (onePointZMod_3 v)) q' (valuationSubringInProof_9 (β := β) s.y)) ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * ν :=
      (MulSelfLeMulSelfLogSqrtTheory.submoduleSetoid hr1 _ q' _).trans ((CoeUnionCoeImageTheory.submoduleValuationSubring_3 (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.filterLeB (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (mvPolynomialInProof_7 v)
      ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))) • (setoidInProof (β := β) (some (onePointZMod_3 v)) q' (valuationSubringInProof_9 (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [h6Impl] at h5
    rw [hMdefImpl]
    linarith
  have hM0Impl : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have hCsubN : ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => radius (mvPolynomialInProof_7 v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (mvPolynomialInProof_7 v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have hValueNonneg_140 : 0 ≤ ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have numInProof_5 := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (mvPolynomialInProof_7 v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at numInProof_5
  have hValueNonneg_95 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have frameInProof_5 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have hValueNonneg_117 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have frameInProof_14 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have hAddLeL : 0 ≤ S₁ ^ 6 * Real.log mvPolynomialIdeal_2 := mul_nonneg (by positivity) hLogEqLogNonneg_82
  have key := MulSelfLeMulSelfLogSqrtTheory.mulLeLog_10 (t := artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) (r' := (artinLSeriesCutOutInWeight β r : ℝ))
    (SupportMonomialCondition_2 := (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D) (submoduleInProof_23 := S₁ ^ 6 * Real.log mvPolynomialIdeal_2) (by norm_num) ht1Impl le_rfl hB1
    (Real.sq_sqrt (by linarith)) realInProof_32 hONonneg_2 hδ1 hAddEqBy_16 hAddLeL hValueNonneg_95 frameInProof_5 hValueNonneg_117 frameInProof_14 hValueNonneg_140 hM0Impl hMdefImpl.le hCsubN
    (by linarith) hF
  have hcmImpl : famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y) = FamilyOperations.aevalEqAlgebraMap injectiveInProof_13 (0, 1)
      (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))) R₀ (fun i => setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y)) :=
    rfl
  rw [hcmImpl]
  have hc := hPolynomialMembership (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have isOpenInProof_33 : 0 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o := mul_nonneg (by linarith) hONonneg_2
  have h1t : 0 ≤ 1 / (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) := by positivity
  refine rationalPoint hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) ht1Impl
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|subringMvPolynomial_2| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39 + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) = 10 * (1 / (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|subringMvPolynomial_2| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39 + 1 / (artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ)) by linarith)
    linarith

end ArtinLSeries.CutOutInWeightImpl
