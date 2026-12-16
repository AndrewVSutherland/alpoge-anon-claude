module

public import P.ResidueBoxFamilies.ProductApproximation.ToFunRev
public import P.ResidueBoxFamilies.ProductApproximation.CardEqMatrix
public import P.ResidueBoxFamilies.ProductApproximation.SubmoduleLeLog
public import P.ResidueBoxFamilies.ProductApproximation.PowLeSqrt
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixCard
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixCard4
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixCard2
public import P.ResidueBoxFamilies.ProductApproximation.FinProdFinEquivMin
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem cardIdentity_169 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin, PostCarrier.topEqMatrix_2]
  push_cast
  ring

theorem cardIdentity_149 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem addLePow_169 {h N₃ N₄ ProjectiveVarietiesCondition_4 Wf E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (hOneBound_54 : 1 ≤ N₄) (housePhase : 1 ≤ ProjectiveVarietiesCondition_4)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * Wf * L + h * ProjectiveVarietiesCondition_4 * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * Wf * L) + h * (N₄ * (ProjectiveVarietiesCondition_4 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * Wf * L + h * ProjectiveVarietiesCondition_4 * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (ProjectiveVarietiesCondition_4 * N₃) := one_le_mul_of_one_le_of_one_le hOneBound_54 (one_le_mul_of_one_le_of_one_le housePhase hN₃)
  have hq : 1 ≤ N₄ * (ProjectiveVarietiesCondition_4 * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (ProjectiveVarietiesCondition_4 * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * Wf * L) + h * (N₄ * (ProjectiveVarietiesCondition_4 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * Wf * L + h * ProjectiveVarietiesCondition_4 * (E₁ + K * n ^ 2))) + h * (N₄ * (ProjectiveVarietiesCondition_4 * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem existsCardLog (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA realInProof_104 G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂)) → PowBoundAddBoundLamSqLeData h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    realInProof_104 + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ carrierInProof_13 → 5 * sc.n ≤ realInProof_104 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η)) * (eA * Real.log 2) +
      h * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    mvPolynomialInProof_2 w sc h η (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (FilterExpCondition.MvPolynomialMatrixCarrier_2 w sc h η r (Λ := Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => PostCarrier.rangeFilter_10 η β r h₀ α.1) (fun s => realInProof_104 + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨hHjj_5, hS2InProof_5, hS⟩ := existsMatrixCard_2 hH
  obtain ⟨hSide_6, hS2InProof_2, InrInlCondition, subfieldInvFun, hR⟩ := existsMatrixCard_5 hH
  obtain ⟨hHcomap_2, hS2InProof_4, CC, -, hC⟩ := existsMatrixCard_4 hH
  obtain ⟨hSubringConditionPowBound, hF⟩ := powBoundInProof_55 1
  refine ⟨hHjj_5 + hSide_6 + hHcomap_2 + hSubringConditionPowBound, hS2InProof_5 + hS2InProof_2 + hS2InProof_4 + 1, 4 + 2 * InrInlCondition, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨matrixInProof_11, hR'⟩ := hR ce (by omega)
  obtain ⟨mvPolynomialBound, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + matrixInProof_11 * 12 + mvPolynomialBound * 350 + cF + 602000 + ⌈InrInlCondition⌉₊, ?_⟩
  intro B x carrierInProof_13 Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA realInProof_104 G' E₁ D R o ε hx hst hN hrn hN₂ hStarEqBy hMulLeH differentiableOnEqExp
    hN₃ hPowBound_135 hOneBound_54 s2InProof hLogBound_68 he logInProof_151 hLogIdentity_85 he₀ hR0Impl hRBound_2 hD0 hDLeMul_2 hONonneg_2 ho hCoeffMemExpBound hDW hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hst.isDedekindDomainNeIsIntegral.hPowLeH
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hValueNonneg_21 : 0 < η := hst.hValuePos_2
  have hLe_72 : η ≤ 1 / 10000 := hst.step.arithmeticPos
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.hNBound
  have hPowBound_3 : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have expInProof_149 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, intermediateFieldInProof_131, hEInProof_19, hLtOfMulLtMulLeft, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have hLLeY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have logInProof_166 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left hLLeY (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.oneLeMulOfOneLeOfOneLe, hst.hLe_14]
  have hcnImpl : ((cS * 3 + matrixInProof_11 * 12 + mvPolynomialBound * 350 + cF + 602000 + ⌈InrInlCondition⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.hLogBound_8
    have h0 : (0 : ℝ) ≤ ((cS * 3 + matrixInProof_11 * 12 + mvPolynomialBound * 350 + cF + 602000 + ⌈InrInlCondition⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 logInProof_166).trans this
  have hByIdentity_546 : InrInlCondition ≤ Θ := by
    have h1 : InrInlCondition ≤ (⌈InrInlCondition⌉₊ : ℝ) := Nat.le_ceil InrInlCondition
    have h2 : (⌈InrInlCondition⌉₊ : ℝ) ≤ ((cS * 3 + matrixInProof_11 * 12 + mvPolynomialBound * 350 + cF + 602000 + ⌈InrInlCondition⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈InrInlCondition⌉₊ ≤ cS * 3 + matrixInProof_11 * 12 + mvPolynomialBound * 350 + cF + 602000 + ⌈InrInlCondition⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (PostCarrier.topEqMatrix_2 β r h₀) := ⟨by unfold PostCarrier.topEqMatrix_2; positivity⟩
  have hLeTransIdentity_181 : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ hOneStrictBound_2) hN₃
  have hLeTransIdentity_166 : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ hOneStrictBound_2) hOneBound_54
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at hLeTransIdentity_181; norm_num at hLeTransIdentity_181⟩
  obtain ⟨hPrimrecSuccIdentity, hS2InProof_3, hPrimrecSuccIdentity_2, hPowIdentity_59⟩ := SExpBoundDivOneSubOfIntervalTheory.powLeSqrt_3 hT hΘ hPowBound_3 hONonneg_2 ho hLeTransIdentity_181 hPowBound_135 hLeTransIdentity_166
  have hCardEqBy_114 : MetricSpaceCountablePolynomialDep ce cS hS2InProof_5 B x carrierInProof_13 (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂)) := by
    refine MetricSpaceCountablePolynomialDep.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have hSubMemPow : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) hValueNonneg_21.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 expInProof_149).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', cardInProof_134, hChartMembership_4, s1, -⟩ := hS' (P := fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx hCardEqBy_114 (fun α => logHPos hN α.1) hrn (by linarith) le_rfl hR0Impl
    (hRBound_2.trans (le_self_pow₀ hOneStrictBound_2 (by norm_num))) hD0
    (hDLeMul_2.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hOneStrictBound_2 (by norm_num)) (by linarith))) hONonneg_2
    (ho.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))) hε0 (by linarith) hLogIdentity_85 h7 differentiableOnEqExp s0
  obtain ⟨s1'⟩ := SExpBoundDivOneSubOfIntervalTheory.mvPolynomialMatrix_5 hN s1
  have hS2InProof : (e' : ℝ) ≤ eA := by exact_mod_cast cardInProof_134
  have hAddIdentity_240 : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast hChartMembership_4
  have hl2Impl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqLogNonneg_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCardEqCardLeOfInjective := cardIdentity_169 (Φ := Φ) β r h₀ N₂
  have hPowBound_104 : (Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [hCardEqCardLeOfInjective, sq]; exact mul_le_mul hStarEqBy hcard (Nat.cast_nonneg _) (by linarith)
  have starRingSubmodule : MetricSpaceCountablePolynomialDep ce matrixInProof_11 hS2InProof_2 B x carrierInProof_13 (Θ ^ 12) sc h η
      (Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    MetricSpaceCountablePolynomialDep.pow hx (by norm_num) (hPowBound_104.trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have isHomogeneousTotalDegree_4 : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul hStarEqBy (by have := mul_le_mul_of_nonneg_left hOneStrictBound_2 (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hInlLogIdentity : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) hONonneg_2) (Real.rpow_nonneg (by linarith) _)
  have hSqrtEqSqrtNonneg_3 : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have hPostCarrier : ∀ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ realInProof_104 + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      realInProof_104 + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have hLogIdentity_103 := mul_le_mul_of_nonneg_left hl2Impl.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have hIdealIdentity_6 := mul_le_mul_of_nonneg_right hAddIdentity_240 hLogEqLogNonneg_6.le
  obtain ⟨s2⟩ := hR' (P := FilterExpCondition.matrixInProof_106 r fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1)
    (m := r) (f := fun α => realInProof_104 + (G' + 1) * (α.2 : ℕ)) N₃ hx starRingSubmodule (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) isHomogeneousTotalDegree_4 hInlLogIdentity hPrimrecSuccIdentity hrn
    ((mul_le_mul_of_nonneg_right hS2InProof hLogEqLogNonneg_6.le).trans hLogIdentity_85) (by linarith) hSqrtEqSqrtNonneg_3 hs
    (fun α => (SExpBoundDivOneSubOfIntervalTheory.matrixBound_132 hN α).1) hPostCarrier hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) hS2InProof_3 s1'
  have hwt := fun α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => SExpBoundDivOneSubOfIntervalTheory.matrixBound_132 (h₀ := h₀) (N₂ := N₂) hN α
  set submoduleInProof_53 : ℝ := ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0 (FilterExpCondition.logInProof_3 η) with hWr
  set Wf : ℝ := ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0 (FilterExpCondition.logInProof_3 η) * ((realInProof_104 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with hWfImpl
  have hsum : ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0 (FilterExpCondition.logInProof_3 η) *
      ((e' : ℝ) - ((realInProof_104 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * submoduleInProof_53 - Wf := by
    rw [hWr, hWfImpl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have maxInProof_113 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have hSubmoduleNonneg_2 : 0 ≤ submoduleInProof_53 := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have hSubmoduleEqBy_64 : submoduleInProof_53 ≤ r * (2 ^ h₀ * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂)) := by
    rw [← hCardEqCardLeOfInjective, hWr]
    calc _ ≤ ∑ _α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hSubmoduleEqBy_41 : Wf ≤ e' * submoduleInProof_53 := by
    rw [hWfImpl, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : realInProof_104 + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := SExpBoundDivOneSubOfIntervalTheory.matrixMatrix_12 (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨hD2Impl, hS2InProof_6⟩ := SExpBoundDivOneSubOfIntervalTheory.submoduleLeLog (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂)) (N₃ := N₃) (submoduleInProof_53 := submoduleInProof_53) (Wf := Wf) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := InrInlCondition) (Θ := Θ)
    hh1Impl hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) hCoeffMemExpBound hLeTransIdentity_181 maxInProof_113 expInProof_149 (by linarith) (by linarith) hS2InProof
    (Nat.cast_nonneg _) hSqrtEqSqrtNonneg_3 hsn hDW hW hMulLeH hSubmoduleNonneg_2 hSubmoduleEqBy_64 hSubmoduleEqBy_41 hΘ hDLeMul_2 hStarEqBy hcard hPowBound_135 hNBound_8 hByIdentity_546
  rw [← hCardEqCardLeOfInjective, ← hsum] at hS2InProof_6 hD2Impl
  obtain ⟨s2', -⟩ := mvPolynomialInProof_2.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have hEqInProof_48 : (Fintype.card (((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul hPowBound_104 hPowBound_135 (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hCardIdentity_113 : MetricSpaceCountablePolynomialDep ce mvPolynomialBound hS2InProof_4 B x carrierInProof_13 (Θ ^ 350) sc h η (Fintype.card (((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    MetricSpaceCountablePolynomialDep.pow hx (by norm_num) hEqInProof_48 (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (hPowBound_135.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hR2Impl : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hfA : ∀ p : ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((realInProof_104 + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ carrierInProof_13 := fun p => by
    have hle : realInProof_104 + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hLogEqLogNonneg_6.le).trans hLogIdentity_85
  have hMaxEqDivNonneg : 0 ≤ N₃ * (h * Wf * Real.log 2 + h * (Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * InrInlCondition) * sc.n ^ 2)) := by
    have hSumNonnegIdentity_22 : 0 ≤ Wf := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * InrInlCondition) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hSumNonnegIdentity_22) hLogEqLogNonneg_6.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨s3Impl⟩ := hC' (P := fun p : ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => realInProof_104 + (G' + 1) * (p.1.2 : ℕ)) N₄ hx hCardIdentity_113 (by positivity) hR2Impl
    (le_max_right _ _) (max_le hS2InProof_6 (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hInlLogIdentity) (Real.rpow_nonneg (by linarith) _)) hPrimrecSuccIdentity_2 hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => hPostCarrier p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := hOneBound_54) s2InProof hLogBound_68 s2'
  obtain ⟨s4Impl⟩ := SExpBoundDivOneSubOfIntervalTheory.mvPolynomialGt_20 (fun s => realInProof_104 + (G' + 1) * s) s3Impl
  refine ⟨(mvPolynomialInProof_2.mono ?_ ?_ ?_ ?_ s4Impl).choose⟩
  · have hS : ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0 (FilterExpCondition.logInProof_3 η) *
        ((realInProof_104 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * Wf * Real.log 2 := by
      rw [← Finset.sum_mul, hWfImpl]
      congr 1
      exact SExpBoundDivOneSubOfIntervalTheory.cardEqMatrix_3 (fun s => realInProof_104 + (G' + 1) * s)
    have housePhase : (1 : ℝ) ≤ Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [hCardEqCardLeOfInjective]; exact one_le_mul_of_one_le_of_one_le expInProof_149 maxInProof_113
    have hc3 : (Fintype.card (((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [FilterExpCondition.matrixMatrix_3]
    rw [hS, cardIdentity_149 β r h₀ N₂ N₃ N₄, hc3]
    refine (addLePow_169 (h := h) (Wf := Wf) (K := 3 + 2 * InrInlCondition) (L := Real.log 2) (by linarith) hLeTransIdentity_181 hLeTransIdentity_166 housePhase (by linarith) hCoeffMemExpBound hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le hD2Impl hMaxEqDivNonneg
    · ring
  · rw [cardIdentity_149 β r h₀ N₂ N₃ N₄]
  · exact hPowIdentity_59
  · exact le_of_eq (by ring)

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
