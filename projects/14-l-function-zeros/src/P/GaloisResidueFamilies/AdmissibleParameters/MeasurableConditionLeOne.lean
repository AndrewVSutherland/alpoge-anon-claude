module

public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.GaloisPrimeEstimates.ArithmeticDegree.GaloisPrimeEstimateInputs
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CardBound
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisResidueFamilies.AdmissibleParameters.ExpLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ExistsNeZeroMeasurableCondition

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem expLePow_8 (w₀ : PairMemDomUpperData L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ),
      w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → IndepConditionNumberFieldIsGalois w c B x sc h') ∧
      ∀ g : TendstoFinsetSumCondition, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.AlgebraMapCondition_4 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact IsLittleOLogIdAtTopFloorNatCastTheory.expLePow_8 L w₀ c c' hc

theorem coefficientNormPowLePowRight_2 {w : PairMemDomUpperData L} {c c' : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : IndepConditionNumberFieldIsGalois w c B x sc h) : IndepConditionNumberFieldIsGalois w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hpowImpl : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hpowImpl
  have hh1Impl : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hs.hPowLeH
  have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT hc
  have hG1Impl : 1 ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.tEqLeSelfPowLe, hs.n_eq, hs.addLeLog.trans hinv, hs.hLe_13, hs.hMulBound_14,
    hpowImpl.trans hs.hPowLeH, hp2.trans hs.mulBoundInProof_2, hp2.trans hs.hPowBound, hs.realInProof_7, ?_, hs.powBoundInProof_17, hs.hLogBound_5, hp2.trans hs.hPowBound_5,
    (pow_le_pow_right₀ hG1Impl hc).trans hs.hPowBound_15⟩, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.mono w hinv hs.thinInProof, hs.algebraMapLeS⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem existsNNRealNeZero (hH : NeZeroMeasurableConditionCondition L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.AlgebraMapCondition_4 c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, MeasurableCondition sc.n (a τ)) → (∀ τ, g.LamCondition (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.MulSemiringActionCarrier sc q a) := by
  obtain ⟨cH, hHc⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g hEBound hW hG hτ hArithmeticActionMemSubmodule a q _ ha hdiscInProof_2 hle prodMulDistribHprod submoduleZMod_124 hq
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  obtain ⟨⟨hK, expInProof_150, hCStrictBound, hlo, hΛ, -, -, -⟩, hPowIdentity_14, hAlgebraMapLeT⟩ := id hW
  have hAddBound_15 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le hCStrictBound
  have logInProof_149 : 1 < g.β * sc.T := by nlinarith
  have hPowEqPowPos_3 : 0 < g.β * sc.T := by linarith
  have powerSeriesCoeff_14 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
  have idealMvPolynomial_4 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMulEqLeMulOfOneLeLeft_2 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15.le) _
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have logInProof_150 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left hLogEqLogNonneg_4 hd1Impl) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp hq0Impl).1 logInProof_150
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.existsComputableEffectiveCase P hP).2
  have hW' : w.AlgebraMapCondition_4 cH sc g sc.T := PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w hW coefficientNormInProof (by omega)
  have hCardEqHY : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left powerSeriesCoeff_14 (pow_nonneg hY _)).trans prodMulDistribHprod
  have hR : sc.T ^ cH ≤ sc.G := idealMvPolynomial_4.trans (hMulEqLeMulOfOneLeLeft_2.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hAddBound_15.le (by omega)) idealMvPolynomial_4 (by positivity) (by positivity)
  have midInProof_2 : w.subalgebraInProof sc.ω := PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 w hPowIdentity_14
  have hsupp : ∀ lab m μ, a lab m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro lab m μ hμ
    obtain ⟨i, hi, hValuePos_29⟩ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i := by
      by_contra hNeInProof
      push Not at hNeInProof
      exact hμ ((hdiscInProof_2 lab).2 m μ hNeInProof)
    obtain ⟨hEraseLeadNatDegreeLe, hMulLeD⟩ := hValuePos_29
    have hη := g.hValuePos_2
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMulLeD
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans expInProof_150
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ logInProof_149 (by omega)
      _ ≤ sc.lo := hlo
  have valuationBound_2 : ∀ lab : L ≃ₐ[ℚ] L, Nonempty (w.AtTopMeasureCondition sc lab q (a lab)) := by
    intro lab
    obtain ⟨J⟩ := hHc w lab sc g hW' (a lab) q (ha lab) (hdiscInProof_2 lab) (hle lab) hCardEqHY hq'
    obtain ⟨J', -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J hR hB hEBound hτ hEBound
    exact ⟨⟨J', midInProof_2, ha lab, hle lab, hsupp lab, submoduleZMod_124, hq⟩⟩
  exact ⟨fun lab => Classical.choice (valuationBound_2 lab)⟩

theorem measurableConditionLeOne_7 (g : TendstoFinsetSumCondition) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    MeasurableCondition m (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 f) g.β g.η) ∧ g.LamCondition (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 f) g.β g.η) ∧
      ∀ j μ, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 f) g.β g.η j μ ≤ 1 := by
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hThin : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.tendstoGtElimDistinct i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have hThin_3 : ∀ i : ℕ, ∀ μ ∈ g.tendstoGtElimDistinct i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have hThin_2 : ∀ j (i : ℕ), ∀ μ ∈ g.tendstoGtElimDistinct i,
      MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := hThin_3 i μ hμ
    have hc := (hThin μ h0 i).1 hμ
    simp only [MatrixInProof.of_applyInProof, MatrixInProof.matrixInProof_42, if_pos h0, hc, add_sub_cancel_right]
  have hMatrixIdentity_164 : ∀ j μ, (∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) → MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have rEqZero : f k ≠ 0 := by omega
      obtain ⟨hk0Impl, hKBound⟩ := hf k rEqZero
      have hknImpl : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0Impl
      refine hμ k.toNat (by omega) ((hThin μ h0 k.toNat).2 ?_)
      rw [hknImpl, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => hMatrixIdentity_164 j μ hμ⟩, fun j μ => ?_⟩
  · unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    split_ifs <;> simp
  · unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [hThin_2 j i μ hμ, hThin_2 j i μ' hμ']
  · unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    split_ifs <;> simp

