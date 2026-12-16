module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroMatrixCondition2
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.UnfoldSubringIdentity
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.ProductApproximation.MulLePow
public import P.ResidueBoxFamilies.ProductApproximation.MulBound2
public import P.ResidueBoxFamilies.ProductApproximation.Height
public import P.ResidueBoxFamilies.ProductApproximation.SqrtBound5
public import P.ResidueBoxFamilies.ProductApproximation.SqrtBound2
public import P.ResidueBoxFamilies.ProductApproximation.PowBound3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

def zilberPinkHeightsEqToL_2 (countableMvPolynomial : ℕ) (FiniteDimensionalStarCondition C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|FiniteDimensionalStarCondition| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + countableMvPolynomial + 100

set_option maxHeartbeats 800000 in
theorem expLeLog_2 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν matrixE U δ δ₁ : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card (SubringOrderExponentTestData Φ β r)) → PowBoundAddBoundLamSqLeData h η β r k₀ →
    (artinLSeriesCutOutInWeight β r : ℝ) ≤ carrierInProof_13 → 1 / β ≤ carrierInProof_13 → Real.exp (-(k₀ * η)) ≤ carrierInProof_13 →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) finiteIndexInProof_18 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ carrierInProof_13 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * matrixE → matrixE ≤ Θ →
    e' + 3 * artinLSeriesCutOutInWeight β r + 2 * sc.n ≤ eq → e₂ + 2 * artinLSeriesCutOutInWeight β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : MvPolynomialCardCondition_14 w sc h η β r Φ finiteIndexInProof_18 k₀ e' e₂
        ((∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + C * h * Fintype.card (SubringOrderExponentTestData Φ β r) * artinLSeriesCutOutInWeight_2 β r * (matrixE + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), NeZeroFamZModCellData w sc (2 ^ eq) ((finiteIndexInProof_18 α).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        CondSuccCondition s.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc (2 ^ e') ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η),
          CondSuccCondition u.u (FamImpl.productSubmodules fun x => (J' x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
  classical
  obtain ⟨countableMvPolynomial, FiniteDimensionalStarCondition, C₁, C₂, C₃, C₄, hM⟩ := maxInProof_70
  obtain ⟨hHMM_6, realInProof_138, hS⟩ := mLeLog_2 hH
  obtain ⟨hPowBoundMax, hF⟩ := powBoundInProof_55 (max (max countableMvPolynomial realInProof_138) 100)
  refine ⟨max hPowBoundMax hHMM_6, max (max countableMvPolynomial realInProof_138) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, hcSImpl⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (zilberPinkHeightsEqToL_2 countableMvPolynomial FiniteDimensionalStarCondition C₁ C₂ C₃ C₄), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η β r Φ _ _ _ finiteIndexInProof_18 k₀ eq eq₁ e' e₂ D R o ν matrixE U δ δ₁ hx hSt hN hLeTransIdentity_8 hβ hX s extInProof hU2Impl hR0Impl hRBound_2
    hD0 hDLeMul_2 hONonneg_2 hOLePow hrn heq hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 realInProof_32 hPowLeMul_3 hMulBound_42 he1 he2Impl hExpIdentity_2 hBijectiveKerEqSpanEq
  have hMonoIdentity_69 := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨hByIdentity, -, -, hDisjointUnionIdentity, hLtOfMulLtMulLeft, hMaxEqBy_2, hCardLeR, hErrBound, hPowBound_3, -⟩ := hcF hx hMonoIdentity_69
  have hMonoIdentity_68 := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right countableMvPolynomial realInProof_138) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := hcSImpl hx hMonoIdentity_68 hN.hValueNonpos hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (zilberPinkHeightsEqToL_2 countableMvPolynomial FiniteDimensionalStarCondition C₁ C₂ C₃ C₄) with hCEqAdd
  have hLeTransIdentity_13 : 100 ≤ c := le_trans (by unfold zilberPinkHeightsEqToL_2; omega) (le_max_right _ _)
  set intermediateFieldInProof_13 : ℝ := ((⌈|FiniteDimensionalStarCondition| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with hKInclusion
  have hIntermediateFieldEqBy_7 : |FiniteDimensionalStarCondition| + |C₁| + |C₂| + |C₃| + |C₄| ≤ intermediateFieldInProof_13 := by
    rw [hKInclusion]; push_cast; linarith [Nat.le_ceil (|FiniteDimensionalStarCondition| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have hIntermediateFieldEqLeAddLeft : 1 ≤ intermediateFieldInProof_13 := by rw [hKInclusion]; exact_mod_cast Nat.le_add_left 1 _
  have hcKImpl : 4 * intermediateFieldInProof_13 ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((zilberPinkHeightsEqToL_2 countableMvPolynomial FiniteDimensionalStarCondition C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [hKInclusion]; unfold zilberPinkHeightsEqToL_2 at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) countableMvPolynomial]
  have hValueNonneg_31 : |FiniteDimensionalStarCondition| ≤ intermediateFieldInProof_13 := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ intermediateFieldInProof_13 := by linarith [abs_nonneg FiniteDimensionalStarCondition, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ intermediateFieldInProof_13 := by linarith [abs_nonneg FiniteDimensionalStarCondition, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have hValuePos_31 : |C₃| ≤ intermediateFieldInProof_13 := by linarith [abs_nonneg FiniteDimensionalStarCondition, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have hValueNonneg_45 : |C₄| ≤ intermediateFieldInProof_13 := by linarith [abs_nonneg FiniteDimensionalStarCondition, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have hTBound_2 : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hByIdentity.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hHMM : 0 < carrierInProof_13 := by linarith [hSt.hLe_20]
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hSt.hLe_20, hSt.hLe_14]
  have hPowEqBy_739 : η * carrierInProof_13 ^ 100 ≤ 1 := by
    have h1 := hSt.hLe_3
    rw [Real.rpow_neg hHMM.le, Real.rpow_natCast] at h1
    have hp : 0 < carrierInProof_13 ^ (max (max countableMvPolynomial realInProof_138) 100) := by positivity
    have h3 : η * carrierInProof_13 ^ (max (max countableMvPolynomial realInProof_138) 100) ≤ 1 := by
      calc η * carrierInProof_13 ^ (max (max countableMvPolynomial realInProof_138) 100) ≤ (carrierInProof_13 ^ (max (max countableMvPolynomial realInProof_138) 100))⁻¹ * carrierInProof_13 ^ (max (max countableMvPolynomial realInProof_138) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.hLe_20]) (le_max_right _ _))
      hSt.hValuePos_2.le) h3
  have b : BaseSqrtLeLeftTheory.Base sc.T h sc.Y carrierInProof_13 Θ η (sc.T ^ (1 / 100000 : ℝ)) c intermediateFieldInProof_13 sc.n :=
    { tEqLeSelfPowLe := hTBound_2, hSEqPow := rfl
      hPowLeH := le_trans (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_13) hSt.isDedekindDomainNeIsIntegral.hPowLeH
      hMulLeY := hDisjointUnionIdentity.trans hLtOfMulLtMulLeft, hLe_20 := hSt.hLe_20, hLe_14 := hSt.hLe_14
      hPowLeS_4 := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (le_max_right _ _)) (by convert hPowBound_3 using 2; norm_num)
      cn := hSt.hLogBound_8, oneLeMulOfOneLeOfOneLe := hSt.oneLeMulOfOneLeOfOneLe, hPowLeC := hcKImpl, hOneLeK := hIntermediateFieldEqLeAddLeft, hNBound := hSt.step.hNBound, hValuePos_2 := hSt.hValuePos_2
      hPowLeOne_2 := hPowEqBy_739, hPowBound_58 := hMaxEqBy_2.hPowBound_8 }
  have hC1Nonneg : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast hLeTransIdentity_13
    push_cast; linarith
  have hC2Nonneg : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast hLeTransIdentity_13
    push_cast; linarith
  have hLeTransIdentity_156 : (countableMvPolynomial : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold zilberPinkHeightsEqToL_2; omega) (le_max_right _ _) : countableMvPolynomial ≤ c)
  have hFinrankLinearMap : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hCastNonnegIdentity_10 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) = (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hMPos : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardEqStep_2 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hMBound_10 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans hCardEqStep_2
  have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hz0Impl : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hPrimrecSuccIdentity : o ≤ 1 := hOLePow.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  obtain ⟨hValuationIdentity_27, hS₁, algebraMapInProof_148, hLe_69⟩ := b.sqrtBound hR0Impl hRBound_2 hONonneg_2 hPrimrecSuccIdentity hCastNonnegIdentity_10 hLeTransIdentity_8 hr1 hFinrankLinearMap hMPos hMBound_10 hz0Impl heq hValueNonneg_31 hρ

  set A := artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (FiniteDimensionalStarCondition * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (artinLSeriesCutOutInWeight β r + 1) + FiniteDimensionalStarCondition * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 with hAEqAdd
  have hAle : A ≤ 7 / 5 * h * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) * (12 * intermediateFieldInProof_13 * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ artinLSeriesCutOutInWeight_3 h * ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold artinLSeriesCutOutInWeight_3; linarith [b.oneLeH]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left hValuationIdentity_27 h0
    rw [hAEqAdd]; unfold artinLSeriesCutOutInWeight_3 at this ⊢; linarith
  obtain ⟨hLamBound_14, hMulBound_38⟩ := b.lamBound_12 algebraMapInProof_148 hLe_69 hAle
  have hDr := b.powBoundInProof_810 algebraMapInProof_148 hLe_69 hCastNonnegIdentity_10 hLeTransIdentity_8 hD0 hDLeMul_2
  have hPowIdentity_788 : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have hLogIdentity_346 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [hPowIdentity_788, Real.log_pow]
  have hPowEqBy_441 : (artinLSeriesCutOutInWeight β r : ℝ) + 1 ≤ (2 : ℝ) ^ artinLSeriesCutOutInWeight β r := by
    have : artinLSeriesCutOutInWeight β r + 1 ≤ 2 ^ artinLSeriesCutOutInWeight β r := (artinLSeriesCutOutInWeight β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ artinLSeriesCutOutInWeight β r = 2 ^ (2 * artinLSeriesCutOutInWeight β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [hPowIdentity_788, hPowIdentity_788, h4]
    have h10Impl := b.powBoundInProof_662 hC1Nonneg
    calc (2 : ℝ) ^ (2 * artinLSeriesCutOutInWeight β r) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * artinLSeriesCutOutInWeight β r) * 2 ^ artinLSeriesCutOutInWeight β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * artinLSeriesCutOutInWeight β r + artinLSeriesCutOutInWeight β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have hPowEqLeTrans_14 : sc.T ^ FiniteDimensionalStarCondition ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [hPowIdentity_788]; exact b.powBoundInProof_837 hValueNonneg_31 (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (hLogIdentity_346 eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.hNBound
  have hPowIdentity_191 : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have hz1Impl : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul hPowIdentity_191 hln2 (by norm_num) (by positivity)
    linarith
  have hZModEqSpan : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [hLogIdentity_346]; exact hBijectiveKerEqSpanEq
  have hq₂ : (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * sc.T ^ countableMvPolynomial * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [hPowIdentity_788, hPowIdentity_788, h4]
    have hc := b.powBoundInProof_662 hLeTransIdentity_156
    calc (2 : ℝ) ^ (2 * artinLSeriesCutOutInWeight β r) * sc.T ^ countableMvPolynomial * 2 ^ e₂ ≤ 2 ^ (2 * artinLSeriesCutOutInWeight β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * artinLSeriesCutOutInWeight β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hGrpOverIdentity_8 : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [hPowIdentity_788, hPowIdentity_788]
    have memComplSingletonIff := b.powBoundInProof_662 hC2Nonneg
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.mulLePow_69 (Nat.cast_nonneg (Fintype.card (SubringOrderExponentTestData Φ β r))) hCardEqStep_2 hz0Impl heq
  have hSqImpl : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hLogIdentity_346]; exact hP1
  have hLogEqBy_53 : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hLogIdentity_346]; exact hP2
  obtain ⟨hN1, hN2, hPowBound_4, extInProof_11, extInProof_19, hPowEqLeTrans_9, extInProof_21⟩ := b.logBound extInProof hU2Impl heq hCardEqStep_2
  have invLeInv : ParWidthFactorialBoundTestData countableMvPolynomial carrierInProof_13 w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := padicAlgCl.mono (le_trans (le_max_left _ _) (le_max_left _ _)) hMaxEqBy_2
      realInProof_8 := hLeTransIdentity_8, mulLeDim := heq, expBound_4 := hX, hLe_21 := hβ, r_le := hrn, logInProof_10 := hsup
      hLoBound := le_rfl, hPowBound_36 := hN1, hPowLeSide := hN2, hUSLePow := le_rfl, arithmeticAllDegreesFormLe := hPowBound_4, logBound_63 := extInProof_11
      hLogLeUS := extInProof_19, card_le := hPowEqLeTrans_9, hPowBound_37 := extInProof_21, hValueNonneg_8 := hValueNonneg, hValueNonneg_10 := hValueNonneg_65
      hONonneg := hONonneg_2, eNonneg := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _, hValueNonneg_13 := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := carrierInProof_13) (q₂ := 2 ^ e₂) (ε := ε) (mvPolynomialIdeal_2 := h * sc.T ^ 2) (S₁ := sc.T)
    (realInProof_39 := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN hByIdentity s hq hPowEqLeTrans_14 hCardLeR hz hz1Impl (Nat.le_ceil _) hMulBound_38 hS₁ hDr hR0Impl coefficientNormInProof invLeInv (by linarith)
    hZModEqSpan hq₂ hGrpOverIdentity_8 hSqImpl hLogEqBy_53
  obtain ⟨logHeightLeNum, hmodImpl, hAlgebraMapIffValuation, -, hupImpl⟩ := H 0
  have hByIdentity_835 : ResidueFamilyEstimates.oneInProof sc 7 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hByIdentity_348 : ResidueFamilyEstimates.oneInProof sc 8 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hUnfoldIdentity_13 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hUnfoldIdentity_32 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 8 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hUnfoldIdentity_19 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have h9Impl : Θ ^ 100 * ResidueFamilyEstimates.oneInProof sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneStrictBound_2 (le_max_right _ _)) hUnfoldIdentity_19) hErrBound
  have hHMM_2 : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have carrierInProof_15 := b.heightImpl (a := artinLSeriesCutOutInWeight_3 h) (C₃ := C₃) rfl algebraMapInProof_148 hLe_69 hM' hMPos realInProof_32 hPowLeMul_3 hONonneg_2 hPrimrecSuccIdentity hCastNonnegIdentity_10 hLeTransIdentity_8 hHMM_2 hLamBound_14 hMulBound_38 hC₁
  have hrange := b.rangeInclusion_5 (a := artinLSeriesCutOutInWeight_3 h) rfl algebraMapInProof_148 hLe_69 hLamBound_14 hCastNonnegIdentity_10 hLeTransIdentity_8 hONonneg_2 hPrimrecSuccIdentity hC₁
  have hHMM_4 := b.sqrtLePow_10 (a := artinLSeriesCutOutInWeight_3 h) rfl algebraMapInProof_148 hCastNonnegIdentity_10 hLeTransIdentity_8 hONonneg_2 hC₁
  have hHMM_3 := b.logLeMul_19 hC₂ hLeTransIdentity_8
  have hSqrtBoundIdentity_4 := b.sqrtBound_50 hC₂ h9Impl hByIdentity_835 hUnfoldIdentity_13 hr0 hFinrankLinearMap hCastNonnegIdentity_10 hLeTransIdentity_8 hONonneg_2 hOLePow
  have hSqrtBoundIdentity_5 := b.sqrtBound_42 hValueNonneg_45 h9Impl hByIdentity_348 hUnfoldIdentity_32 hr0 hFinrankLinearMap hCastNonnegIdentity_10 hLeTransIdentity_8 hONonneg_2 hOLePow
  refine ⟨{ u := famBox_3 h (2 ^ e') ⌈A⌉₊ (valuationSubringInProof_9 (β := β) s.y)
            rat := rationalPoint logHeightLeNum hrange (by linarith only [carrierInProof_15]) hHMM_4
            mod := hXValueNonneg hmodImpl le_rfl (b.mulBoundInProof_262 (a := artinLSeriesCutOutInWeight_3 h) rfl algebraMapInProof_148)
            abv := artinLSeriesAct (by linarith only [hHMM_3]) (by linarith only [hSqrtBoundIdentity_4]) hAlgebraMapIffValuation
            upper := fun ζ hζ => actInProof (hupImpl ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold ZeroFreeHalfPlane.toFunToLex; linarith only [hSqrtBoundIdentity_5]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 hSubMemPow valuationAlgebraMap_5 J'
  have hok : ∀ α, (finiteIndexInProof_18 α).SubringLamCondition r k₀ (logInProof_13 η) := fun α => unfoldSubringIdentity hN (s.hAddBound_3 α) (s.hLe_24 α) (s.hValueEqZero_3 α)
  have hLogEqLogNonneg_94 : 0 ≤ Real.log 2 := by linarith
  have hLogIdentity_302 : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) hLogEqLogNonneg_94
  obtain ⟨hLogLeU, mvPowerSeriesPderiv_2⟩ := b.logBound_33 heq
  have hLogIdentity_92 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [hLogIdentity_346]; linarith
  have hLogIdentity_130 : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hLogIdentity_346]; exact hLogLeU
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have hLogEqLeTrans_3 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [hLogIdentity_346]; push_cast; linarith
  have hLogIdentity_142 : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hLogIdentity_346]; push_cast; linarith
  have hqQ : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [hPowIdentity_788, hPowIdentity_788, pow_add]
    exact mul_le_mul_of_nonneg_left (b.powBoundInProof_662 hC1Nonneg) (by positivity)
  set J : ∀ α, w.AtTopMeasureCondition sc (2 ^ eq) ((finiteIndexInProof_18 α).of_applyInProof h η) := fun α =>
    Classical.choice ((hsup _ (hok α)).1 (2 ^ eq) hLogIdentity_92 hLogIdentity_130) with hJImpl
  have hnα : ∀ α, CondSuccCondition (ζ α).toFamImpl (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl (2 / sc.T) := by
    intro α
    obtain ⟨hIndep_13, hArithmeticIdentity_4, -⟩ := ResidueFamilyEstimates.existsOneDivInvAnti hByIdentity hLogIdentity_130 (J α)
    rw [← hArithmeticIdentity_4]
    exact ResidueFamilyEstimates.coefficientNormLeTrans hqQ hLogIdentity_142 (Classical.choice ((hsup _ (hok α)).1 (2 ^ (eq + 2 * sc.n)) hLogEqLeTrans_3 hLogIdentity_142)) (ζ α) hIndep_13
  have hpi := CondSuccCondition.productSubmodules hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have hDistIdentity_7 : CondSuccCondition s.y (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := valuationAlgebraMap_5 X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have hYDvdQ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [hPowIdentity_788]; exact b.powBoundInProof_665 hSt.isDedekindDomainNeIsIntegral.hLe_13 hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 hLogIdentity_92 hYDvdQ J hDistIdentity_7 J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := Real.one_le_sqrt.mpr (hMPos.trans hMM')
  have hIntegrableGtMul : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have hbdImpl := b.sqrtBound_13 (a := artinLSeriesCutOutInWeight_3 h) (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ)) hValuePos_31 h9Impl hByIdentity_835 hUnfoldIdentity_13 hr0 hFinrankLinearMap hCastNonnegIdentity_10 hLeTransIdentity_8 hONonneg_2 hOLePow rfl algebraMapInProof_148 hε0 hm hIntegrableGtMul
  exact fun X hX => (hfin X hX).trans hbdImpl

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
