module
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtIccLog
public import P.GaloisPrimeEstimates.TowerConstants.LogConditionGtPow
public import P.GaloisPrimeEstimates.TowerConstants.ExpBound3
public import P.GaloisPrimeEstimates.TowerConstants.PrimesGtTowerConstants
public import P.GaloisPrimeEstimates.TowerConstants.PrimesGtToNNReal
public import P.GaloisPrimeEstimates.ProfileRealization.MinGt
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUnivSqrt
public import P.GaloisPrimeEstimates.TowerConstants.HstToNNReal
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.TowerConstants.ExpCondition
public import P.GaloisPrimeEstimates.TowerConstants.PowBound2
public import P.GaloisPrimeEstimates.TowerConstants.PrimesGtTowerConstants2
public import P.GaloisPrimeEstimates.TowerConstants.PrimesGtToNNReal3
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants
public import P.GaloisPrimeEstimates.TowerConstants.RangeLePow
public import P.GaloisPrimeEstimates.TowerConstants.ConeLeRange

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.DepTauCardDepData ZeroFreeHalfPlane.MGeRevPermApplyTheory

section ConeClosedBallCondition
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem coneLePow (isLtInProof_6 : MGeLogTopLeData κ ω g Lp m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g Lp m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g Lp m h ℓ wd iA tA)
    (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.finrankZMod (P : ℕ) (2 * m)
        (minIccLog m (2 ^ h) k wd (r (hEquiv x).1) (logExp g Lp m ℓ wd)
          (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt) (hEquiv x).1 (hEquiv x).2)
        ((towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound (iA (hEquiv x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.finrankZMod (P : ℕ) (2 * m)
        (minIccLog m (2 ^ h) k wd (r (hEquiv x).1) (logExp g Lp m ℓ wd)
          (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt) (hEquiv x).1 (hEquiv x).2)
        ((towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound (iA (hEquiv x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((minIccLog m (2 ^ h) k wd (r (hEquiv x).1) (logExp g Lp m ℓ wd)
            (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt) (hEquiv x).1 (hEquiv x).2 d μ : ℝ) -
            ((towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound (iA (hEquiv x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (hEquiv x).1
    set a := (hEquiv x).2
    set t := towerConstants_2 hT α a α.isLt
    have hst := measurableConditionLogExp (ℓ := ℓ) hT α a
    refine coneLeRange (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.hValuePos hst.1 ?_ ?_ ?_
    · intro d
      unfold TowerConstantsImpl.rangeCardBound
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := oneBound_63 m (2 ^ h) k wd (r α) (logExp g Lp m ℓ wd) t α a d μ
        have h1 : ((minIccLog m (2 ^ h) k wd (r α) (logExp g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold TowerConstantsImpl.rangeCardBound
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.cardBound_2 i then (g.tendstoGtElimDistinct i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.tendstoGtElimDistinct i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ hNeInProof
      rcases hNeInProof with hNeInProof | hNeInProof
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          hNeInProof (logExpEqZero isLtInProof_6 hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold TowerConstantsImpl.rangeCardBound at hNeInProof
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.tendstoGtElimDistinct i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.hValuePos_2.le])
            nlinarith [g.hValuePos]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.hValuePos.le
            · exact g.hValuePos_2.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((minIccLog m (2 ^ h) k wd (r (hEquiv x).1) (logExp g Lp m ℓ wd)
            (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt) (hEquiv x).1 (hEquiv x).2 d μ : ℝ) -
            ((towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound (iA (hEquiv x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((minIccLog m (2 ^ h) k wd (r y.1) (logExp g Lp m ℓ wd)
            (towerConstants_2 hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((towerConstants_2 hT y.1 y.2 y.1.isLt).rangeCardBound (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv hEquiv _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := rangeLePow_4 isLtInProof_6 hT hE

private theorem toNNRealLeOne_4 (hT : MGeValuePosKPosMGeData g Lp m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    MeasurableCondition (2 * m) (fun i μ => (matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal) ∧
      ∀ i μ, ((matrixEqCard (2 ^ h) a (iccLog m k wd (r α) μ i / logInProof_9 (mGe m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableConditionGtIccLog hT α a, fun i μ => by exact_mod_cast ZeroFreeHalfPlane.MGeRevPermApplyTheory.toNNRealLeOne _ _ _⟩

private theorem toNNRealLeOne_3 (hm : 1 ≤ m) (α : ℕ) :
    MeasurableCondition (2 * m) (digitsInProof fun ν => (matrixEqCard (2 ^ h) α (logExp g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (digitsInProof (fun ν => (matrixEqCard (2 ^ h) α (logExp g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableCondition_12 (by omega) (ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableGtToNNReal g Lp m (2 ^ h) α ℓ wd)
    (fun μ => ZeroFreeHalfPlane.MGeRevPermApplyTheory.toNNRealLeOne _ _ _),
    fun i μ => ZeroFreeHalfPlane.MGeRevPermApplyTheory.oneBound_48 (fun μ => ZeroFreeHalfPlane.MGeRevPermApplyTheory.toNNRealLeOne _ _ _) i μ⟩

private theorem isLtLeOne (hT : MGeValuePosKPosMGeData g Lp m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    MeasurableCondition (2 * m) ((towerConstants_2 hT α a α.isLt).rangeCardBound Lp) ∧
      ∀ i μ, (((towerConstants_2 hT α a α.isLt).rangeCardBound Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨ZeroFreeHalfPlane.MGeRevPermApplyTheory.measurableConditionTowerConstants hT α a, fun i μ => by exact_mod_cast ZeroFreeHalfPlane.MGeRevPermApplyTheory.oneBound_54 _ _ _ _⟩

end ConeClosedBallCondition

theorem powBoundInProof_150 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : NeZeroLogCondition L) (hP : NeZeroAlgebraMapCondition L) (hR : LamNeZeroCondition L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (g : TendstoFinsetSumCondition) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : UltrafilterTendstoAtTopRepData)
      (iA tA : ℕ → ℕ) (r : ℕ → ℝ) (hT : MGeValuePosKPosMGeData g Lp m (2 ^ h) k wd r iA tA)
      {σ : Type} [Fintype σ] [DecidableEq σ] (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd → ExpCondition_4 g Lp m h ℓ wd iA tA →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ rankLeMinpoly S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      LogCondition κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.AtTopMeasureCondition sc β q
          ((towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt).rangeCardBound (iA (hEquiv x).1)),
        w.GenusTailGtCondition J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.logConditionGtIccLog L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.logConditionGtPow L hL
  obtain ⟨κ₃, hLe_90, H₃⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.expBound_11 L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA tA r hT σ _ _ hEquiv q _ isLtInProof_6 hE hω hn hlo hY frameInProof_2 hτ he hq J
  have hOneStrictBound_3 : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have hCardBound_13 : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have leMulOfPosLeft_2 : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with hLogIdentity_6
  subst hω
  have hIsLt := isLtInProof_6.1
  have hS : (100 : ℝ) ≤ S := hIsLt.powBoundAlgebraMap.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hIsLt.m_ge
  have hLogEqLeTrans : (1 : ℝ) ≤ 200 * ℓ := by linarith [hIsLt.hLe_8]
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) (ZeroFreeHalfPlane.MGeRevPermApplyTheory.powLeWd hIsLt)
  have hA0Impl : (0 : ℝ) < 2 ^ h := by positivity
  have hrunImpl := ZeroFreeHalfPlane.Field.QuantitativeImpl.MGeRevPermApplyTheory.primesGtIccLog (w := w) isLtInProof_6 hT hEquiv hq (fun α => ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (isLtInProof_6.mono hκ₁ hOneStrictBound_3)
      ⟨by linarith [(hT.submoduleIffSub α α.isLt).1], (hT.submoduleIffSub α α.isLt).2⟩ (ZeroFreeHalfPlane.MGeRevPermApplyTheory.logCondition hIsLt hOneStrictBound_3 hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLogEqLeTrans hOneStrictBound_3) (by positivity)) le_rfl)
  have hlowImpl := ZeroFreeHalfPlane.Field.QuantitativeImpl.MGeRevPermApplyTheory.primesGtTowerConstants (w := w) isLtInProof_6 hT hEquiv hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (towerConstants_2 hT (hEquiv x).1 (hEquiv x).2 (hEquiv x).1.isLt) (isLtInProof_6.mono hκ₂ hCardBound_13)
    (by rw [towerConstantsIdentity hT]; exact mulBoundInProof_17 hT _ (hEquiv x).2.isLt) (ZeroFreeHalfPlane.MGeRevPermApplyTheory.logCondition hIsLt hCardBound_13 hq))
  have hlo := ZeroFreeHalfPlane.Field.QuantitativeImpl.MGeRevPermApplyTheory.primesGtToNNReal (w := w) isLtInProof_6 hE hEquiv hq hLe_90 leMulOfPosLeft_2
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr hEquiv, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have elimSym_2 := isLtInProof_6.powLeQ hq isLtInProof_6.cardLeOne σ
  have ballInProof_13 : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := hIsLt.powBoundInProof_5
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 hA0Impl.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [hIsLt.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [hIsLt.hPowLeS]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨branchInProof_26, htargetInProof, hMem_39⟩ := ZeroFreeHalfPlane.MGeRevPermApplyTheory.powBoundInProof_153 hIsLt
  obtain ⟨he₁, hOneBound_34, hHePowBound, heImpl, hfin⟩ := ZeroFreeHalfPlane.MGeRevPermApplyTheory.powBoundInProof_175 hIsLt sc.valuePos.le he
  have hIsChainAppendIdentity := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.minGt isLtInProof_6.powBoundAlgebraMap elimSym_2.1 ballInProof_13 (fun P hP _ => elimSym_2.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (toNNRealLeOne_4 hT (hEquiv x).1 (hEquiv x).2).1
      · exact (toNNRealLeOne_3 hAStrictBound _).1
      · exact (isLtLeOne hT (hEquiv x).1 (hEquiv x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(toNNRealLeOne_4 hT (hEquiv x).1 (hEquiv x).2).2 i μ, (toNNRealLeOne_3 (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) hAStrictBound
        (2 ^ h - 1 - ((hEquiv x).1 : ℕ))).2 i μ, (isLtLeOne hT (hEquiv x).1 (hEquiv x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact hOneBound_34)
    (by rw [hcard]; linarith) hrunImpl hlo hlowImpl
  rw [hcard] at hIsChainAppendIdentity
  have hQuantitativeIdentity_2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.mono' hIsChainAppendIdentity htargetInProof le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨hEquiv.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at hQuantitativeIdentity_2
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) frameInProof_2
  have hap := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.spanUnivSqrt w (sc := sc) hQuantitativeIdentity_2 J
    (fun P _ x => by rw [hn]; exact measurableConditionLogExp hT (hEquiv x).1 (hEquiv x).2)
    (fun P x i μ => oneBound_63 _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact coneLePow hIsLt hT hE hEquiv P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := hIsLt.hLogLePow P hP
      have hMulLtN : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this hMulLtN)
    hτ (by linarith) (le_trans frameInProof_2 sc.maxBound) hMem_39 heImpl hN (le_trans (ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.UltrafilterFilterAtTopUniformOnData.algebraMapLeS w isLtInProof_6.powBoundAlgebraMap) hST) X hX
  rw [hcard]
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
