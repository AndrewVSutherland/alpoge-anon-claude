module
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixNeZeroCondition
public import P.ResidueBoxProfiles.RationalPointProperty.OneLeSqrt
public import P.RationalPointApproximation.FamilyOperations.PointsHy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroMatrixCondition_6 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ} {R₀ : ℕ} {Θ envInProof US zc : ℝ} {ε : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → envInProof ≤ Real.log q → 1 ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ → artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 →
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AtTopMeasureCondition sc q ((finiteIndexInProof_18 α).of_applyInProof h η),
      CondSuccCondition s.y (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc q' ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η),
        CondSuccCondition (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (FamImpl.productSubmodules fun x => (J' x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
          ((C * ε + C * ResidueFamilyEstimates.oneInProof sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C * realInProof_39) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) + C * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39) + 1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + ResidueFamilyEstimates.oneInProof sc 7))

set_option maxHeartbeats 800000 in
theorem maxInProof_65 : NeZeroMatrixCondition_6 := by
  obtain ⟨c₁, C₁, hI⟩ := maxCoefficientNorm
  obtain ⟨C₂, hC₂, hL⟩ := BoxOneLeSqrtTheory.oneLeSqrt_2
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z R₀ Θ envInProof US zc ε
    hN hT s hq hPowEqLeTrans_14 hCardLeR hz hUBound_6 hz1Impl hR₀ hMulBound_38 hS₁ hD invLeInv hYDvdQ J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have hLeMaxLeftIdentity_8 : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have hLeMaxRightIdentity_14 : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hCardEqMono := invLeInv.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hCardEqMono.maxBound
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; have := (Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := mul_pos (by unfold artinLSeriesCutOutInWeight_3; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) with adicAbvAddLeMax_2
  have normAddLe : (t : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := Real.coe_toNNReal _ ht.le
  have htposImpl : 0 < t := Real.toNNReal_pos.mpr ht
  have hptImpl : GcdCondition onePointZMod_3 (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [onePointZMod_3]⟩
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hSqrtEqLeTrans : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ hValuationIdentity_3)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ hValuationIdentity_3
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ realInProof_39 := le_trans (by have := hCardLeR.hPowBound_6; positivity) hCardLeR.hLe_9
  have hW : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (artinLSeriesCutOutInWeight β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (artinLSeriesCutOutInWeight β r + 1)), Fintype.card_fin]; push_cast; ring
  have hSqrtIdentity_4 : Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hSqrtEqBy_6 : 0 ≤ ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [hSqrtIdentity_4, ← mul_assoc]; exact mul_nonneg hSqrtEqLeTrans (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by
    intro l
    have : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
      unfold artinLSeriesCutOutInWeight_4
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight_2 β r by unfold artinLSeriesCutOutInWeight_2; omega)
    exact_mod_cast this
  have hIsIntegralIdentity_3 : Real.sqrt (∑ l : Fin (artinLSeriesCutOutInWeight β r + 1),
      ((artinLSeriesCutOutInWeight_4 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hSqrtEqBy_6, ?_⟩
    calc ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), ((artinLSeriesCutOutInWeight_4 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : CondSuccCondition (valuationSubringInProof_9 (β := β) s.y) (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
    have h0 : CondSuccCondition (valuationSubringInProof_9 (β := β) s.y) (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) _ :=
      CondSuccCondition.comapSubmodule _ (CondSuccCondition.productSubmodules fun l : Fin (artinLSeriesCutOutInWeight β r + 1) => CondSuccCondition.smul (artinLSeriesCutOutInWeight_4 β r l) hε)
    intro X hX
    exact (h0 X hX).trans hIsIntegralIdentity_3
  have kInProof : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≠ 0 := by linarith
  have hValueNeZero_21 : ∀ i : Fin 3, CondSuccCondition (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y))
      (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
    intro i
    have h3 := CondSuccCondition.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => q') (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
        (CondSuccCondition.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ kInProof _
  set R₀' : ℕ := max R₀ (⌈artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2⌉₊ + 2) with hPowBound_89
  have hUnivEqCardUniv : R₀ ≤ R₀' := le_max_left _ _
  have hhT : 100 ≤ h * sc.T := by nlinarith
  have hG2Impl : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) hCardEqMono.hPowBound_5
  have hScEqLeTrans : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right hhT (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := hG2Impl
  have hG1Impl : 1 ≤ sc.G := by linarith
  have hLeTransIdentity_8 : (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    unfold artinLSeriesCutOutInWeight
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.hValuePos]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.hLe_12 hr0
    linarith
  have hOneStrictBound_2 : 1 ≤ Θ := le_trans (by linarith) invLeInv.realInProof_8
  have hPowBound_3 : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ hOneStrictBound_2 (by have := le_max_right c₁ 2000; omega)) hCardEqMono.hPowBound_10
  have hPowIdentity_880 : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hOneStrictBound_2 (le_max_right c₁ 2000)) hCardEqMono.hPowBound_10
  have hPowEqBy_12 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hPowIdentity_880 (by positivity)
  have hLogEqBy_142 : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := invLeInv.arithmeticAllDegreesFormLe
    have h2 := invLeInv.hPowLeSide
    have h3 := invLeInv.hUSLePow
    have h4 := invLeInv.mulLeDim
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
    linarith
  have hMulEqMulNonneg_3 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold artinLSeriesCutOutInWeight_3
    have hx : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [invLeInv.realInProof_8]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [hPowBound_89, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2)]
  have hR2Impl : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [hPowBound_89, Nat.cast_max]
    have subgroupInProof_13 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ hG1Impl (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r ≤ sc.G := by linarith
    have hx1 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have hG3 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ hG1Impl (by norm_num)
    have hPowIdentity_939 : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e3Impl : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e4 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (artinLSeriesCutOutInWeight β r + 1) := Real.sqrt_nonneg _
  have hCastNonnegIdentity_10 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := by positivity
  have hSqrtCard : C₂ * artinLSeriesCutOutInWeight_2 β r * A * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ := by
    have hS1 := hCardLeR.hPowBound_6
    rcases le_or_gt 0 A with hA0Impl | hA0Impl
    · have hC0Impl : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ artinLSeriesCutOutInWeight_2 β r * A * (artinLSeriesCutOutInWeight β r + 1) := by
        have : (0 : ℝ) ≤ artinLSeriesCutOutInWeight_2  β r := by linarith
        exact mul_nonneg (mul_nonneg this hA0Impl) hCastNonnegIdentity_10
      have := mul_le_mul_of_nonneg_right hLeMaxRightIdentity_14 h2
      linarith
    · have hCoeffNeHX : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       hCoeffNeHX) hA0Impl).le hCastNonnegIdentity_10
      linarith
  have sqrtCard_3 : C₂ * A * (artinLSeriesCutOutInWeight β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [normAddLe, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with hA0Impl | hA0Impl
    · have h2 : 0 ≤ A * (artinLSeriesCutOutInWeight β r + 1) := mul_nonneg hA0Impl hCastNonnegIdentity_10
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLeMaxRightIdentity_14 h2) ht.le
      have k2Impl := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ hA0Impl).le hCastNonnegIdentity_10) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have hinImpl := fun i => hL (q' := q') hN s.rat ho hCardLeR hz hz1Impl hSqrtCard hD sqrtCard_3 i
  have hc1 : CondSuccCondition (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (famBox_3 h q' R₀' (valuationSubringInProof_9 (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39))) + 4 / t) :=
    pointsInProof_2 injectiveInProof_13 hptImpl (by norm_num) htposImpl hUnivEqCardUniv _ hinImpl
  have hc2Impl : CondSuccCondition (famBox_3 h q' R₀' (valuationSubringInProof_9 (β := β) s.y))
      (famBox_3 h q' R₀' (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) + 2 / t) :=
    CondSuccCondition.aevalEqAlgebraMap injectiveInProof_13 hptImpl (by norm_num) htposImpl R₀' hValueNeZero_21
  have hSqrt_21 : ParWidthFactorialBoundTestData c₁ Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 :=
    { invLeInv with
      env := BoxShearEstimates.padicAlgCl.mono (le_max_left c₁ 2000) invLeInv.env
      hValueNonneg_8 := le_rfl
      hValueNonneg_10 := le_rfl
      hONonneg := le_rfl
      eNonneg := le_rfl
      hValueNonneg_13 := le_rfl }
  have hPowEqLeTrans_101 : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hLeMaxLeftIdentity_8) hPowEqLeTrans_14
  have hUS : Real.log q ≤ US := by
    have h1 := invLeInv.arithmeticAllDegreesFormLe
    have h2 := invLeInv.hPowLeSide
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN hSqrt_21 s.hAddBound_3 s.hLe_24 s.hValueEqZero_3 s.hSubringIdentityIdentity hq hPowEqLeTrans_101
    hUBound_6 hUS hYDvdQ hLogEqBy_142 hR1 hR2Impl J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := hc2Impl X hX
  have d3 := hc3 X hX
  clear hc1 hc2Impl hc3 hinImpl hValueNeZero_21 hw hε hI hL hSqrt_21
  have hC0Impl : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have hValueNonneg_56 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hsWImpl : 0 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := Real.sqrt_nonneg _
  have hSupportMembership_2 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)).Y X)
    ((famBox_3 h q' R₀' (valuationSubringInProof_9 (β := β) s.y)).Y X)
    ((famBox_3 h q' R₀' (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X)
    ((FamImpl.productSubmodules fun x => (J' x).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X)
  rw [normAddLe] at d1 d2
  have k1Impl : 4 * (C₂ * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39))) ≤ C * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39)) := by
    have hX : 0 ≤ Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have k2Impl : C₁ * (1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) + 6 * (1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) ≤ C * (1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) := by
    have h6Impl : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h6Impl hinv.le
    linarith only [this]
  have q4Impl : 4 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) = 4 * (1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) := by ring
  have q2Impl : 2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) = 2 * (1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) := by ring
  have mvPolynomialGt : C₁ / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) = C₁ * (1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) := by ring
  have k3 : ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [mul_assoc]
    have hLeMaxLeftIdentity_13 : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right hLeMaxLeftIdentity_13 hSqrtEqBy_6
    linarith only [this]
  have k4 : C₁ * ResidueFamilyEstimates.oneInProof sc 7 ≤ C * ResidueFamilyEstimates.oneInProof sc 7 := mul_le_mul_of_nonneg_right hLeMaxLeftIdentity_8 hValueNonneg_56
  have k5 : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hLeMaxLeftIdentity_8 hSupportMembership_2
  have k6 : 0 ≤ (C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C * realInProof_39) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    positivity
  have frameInProof_6 : (C₁ * ResidueFamilyEstimates.oneInProof sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) ≤
      (C * ResidueFamilyEstimates.oneInProof sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [k4, k5]) hsWImpl
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [k1Impl, k2Impl, k3, k4, k5, k6, frameInProof_6, q4Impl, q2Impl, mvPolynomialGt, hValueNonneg_56, hinv, hC0Impl, hsWImpl, hSqrtEqBy_6, hSupportMembership_2, hLeMaxLeftIdentity_8]

end ArtinLSeries.CutOutInWeightImpl
