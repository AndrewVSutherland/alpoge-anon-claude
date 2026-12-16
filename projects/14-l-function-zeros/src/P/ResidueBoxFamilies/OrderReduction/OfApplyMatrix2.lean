module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ZModEqSpanRange
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.DistLeMatrix
public import P.GaloisPrimeEstimates.TowerConstants.IoiBound
public import P.PrimeDigitModels.FibDistanceBounds.SpanRangeIdentity
public import P.LogMeasureWeights.ConePointAverages.ValuationIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem ofApplyEqLog (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    ofApply h η (matrixInProof_118 A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [ofApply, MatrixInProof.of_applyInProof, hμ, ↓reduceIte, matrixInProof_118, matrixInProof_119, MatrixInProof.matrixInProof_42]

theorem ofApplyEqZero_4 (P : σ → MatrixInProof) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : ofApply h η P α j μ = 0 := by
  simp [ofApply, MatrixInProof.of_applyInProof, not_lt.2 hμ]

theorem ofApplyEqLog_3 (e : InjectiveElimCondition Pl rInProof_4 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    ofApply h η (matrixInProof_148 e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then ofApply h η (matrixInProof_118 A f) (e.up π) j μ - InjectiveElimCondition.existsMatrixTrace h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else ofApply h η (matrixInProof_118 A f) (e.up π) j μ := by
  simp only [ofApply, MatrixInProof.of_applyInProof, hμ, ↓reduceIte, matrixInProof_148, InjectiveElimCondition.matrixInProof_254, InjectiveElimCondition.up, Equiv.symm_apply_apply]

theorem ofApplyEqLog_2 (e : InjectiveElimCondition Pl rInProof_4 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then ofApply h η (matrixInProof_118 A f) (e.lo π) j μ + InjectiveElimCondition.existsMatrixTrace h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else ofApply h η (matrixInProof_118 A f) (e.lo π) j μ := by
  simp only [ofApply, MatrixInProof.of_applyInProof, hμ, ↓reduceIte, matrixInProof_148, InjectiveElimCondition.matrixInProof_254, InjectiveElimCondition.lo, Equiv.symm_apply_apply]
  rfl


theorem expStrictBound_5 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log formHeightInProof_9] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log formHeightInProof_9, div_le_iff₀ hh] at this
    linarith

theorem lamNonneg_3 {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (expInProof_149 : H * Real.exp (-η) < μ) (hH2 : μ ≤ H)
    (hHLeMul : H ≤ 1.9 * h) (hlam : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have hLamNonneg_2 : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hExpEqOneLeExp : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hH0 : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) hLamNonneg_2.le
  · rw [div_le_iff₀ hLamNonneg_2]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem jLtExp_2 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have htposImpl : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have hh : 0 < h := lt_of_lt_of_le htposImpl hH.wLeV
  have hη := hH.hValuePos_2
  obtain ⟨hb1, hb2⟩ := expStrictBound_5 hh hη hμ
  rw [← hκ] at hb1 hb2
  have hA0Impl : A ≠ 0 := by
    intro h0
    have := hH.rBound_4
    rw [h0] at this
    norm_num at this
  have hNeInProof : matrixInProof_118 A f (e.up π) j κ ≠ 0 := by
    simp only [matrixInProof_118, matrixInProof_119, MatrixInProof.matrixInProof_42, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact hA0Impl
  obtain ⟨hk0Impl, hk1Impl⟩ := (hH.ok (e.up π)).2.2.2 j κ hNeInProof
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.valuationLeOne_2 _ _)
  have hMatrixIdentity_3 : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.hValueNonneg_14 hk0Impl
  have hk1' : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hk1Impl
  have hWithZeroIdentity : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg hMatrixIdentity_3 hη.le)
  have hWithZeroIdentity_2 : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk1' hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem ofApplyMatrix_3 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • ofApply h η (matrixInProof_118 A f) (e.up π) - Cone.toNNRealInProof_6 k (t • ofApply h η (matrixInProof_118 A f) (e.up π))
        (t • ofApply h η (matrixInProof_118 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (ofApply h η (matrixInProof_148 e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • ofApply h η (matrixInProof_118 A f) (e.up π) - Cone.toNNRealInProof_6 k (t • ofApply h η (matrixInProof_118 A f) (e.up π))
        (t • ofApply h η (matrixInProof_118 A f) (e.lo π)))) j μ ≠ ofApply h η (matrixInProof_148 e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have htposImpl : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have ht0Impl : t ≠ 0 := ne_of_gt hH.valuePos_5
  have hLe_72 : 0 ≤ η / 4 := by linarith [hH.hValuePos_2]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.toNNRealInProof_6]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [ofApplyEqZero_4 _ hμ, hLe_72]
  rw [ofApplyEqLog_3 e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, hHNcard_2, hLam_59, hHLeMul, hLam_50, hLam_58⟩ := jLtExp_2 hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with hPInProof_3
    have hA0Impl : A ≠ 0 := by
      intro h0
      have := hH.rBound_4
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.rBound_4
    have hX : ofApply h η (matrixInProof_118 A f) (e.up π) j μ = A := by
      rw [ofApplyEqLog A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : ofApply h η (matrixInProof_118 A f) (e.lo π) j μ = 0 := by
      rw [ofApplyEqLog A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have hNeInProof : ¬ (t * A = t * 0) := by simp [ht0Impl, hA0Impl]
    rw [if_neg hNeInProof]
    have hk0Impl : (0 : ℝ) < k := by have := hH.powLeCur; exact_mod_cast (by omega : 0 < k)
    have hlam := hH.univIdentity
    have hLamEqPowBound := hH.powBoundInProof_15
    have hh : 0 < h := lt_of_lt_of_le htposImpl hH.wLeV
    have hsh : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have hShiftLastCoordEqBy_2 : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, hsh, NNReal.coe_mul, div_le_iff₀ hk0Impl]
      nlinarith
    have hGenIdentity : ((InjectiveElimCondition.existsMatrixTrace h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [InjectiveElimCondition.existsMatrixTrace, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have hLamEqBy_30 : InjectiveElimCondition.existsMatrixTrace h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, hGenIdentity, div_le_iff₀ (by linarith)]
      nlinarith
    have hvalImpl : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - InjectiveElimCondition.existsMatrixTrace h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub hShiftLastCoordEqBy_2, NNReal.coe_sub hLamEqBy_30, hsh, hGenIdentity, NNReal.coe_inv, NNReal.coe_mul, hlam]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := lamNonneg_3 hh hH.hValuePos_2 hLam_50 hLam_58 hHLeMul hLamEqPowBound
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [hvalImpl, abs_of_nonneg hg0]
    exact hg1
  · have heq : ofApply h η (matrixInProof_118 A f) (e.up π) j μ = ofApply h η (matrixInProof_118 A f) (e.lo π) j μ := by
      rw [ofApplyEqLog A f hμ, ofApplyEqLog A f hμ]
      congr 1
      have hplImpl := hH.finsuppEqAdd π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hplImpl.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, ht0Impl, hLe_72]

theorem ofApplyMatrix {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • ofApply h η (matrixInProof_118 A f) (e.lo π) + Cone.toNNRealInProof_6 k (t • ofApply h η (matrixInProof_118 A f) (e.up π))
        (t • ofApply h η (matrixInProof_118 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • ofApply h η (matrixInProof_118 A f) (e.lo π) + Cone.toNNRealInProof_6 k (t • ofApply h η (matrixInProof_118 A f) (e.up π))
        (t • ofApply h η (matrixInProof_118 A f) (e.lo π)))) j μ ≠ ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have htposImpl : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have ht0Impl : t ≠ 0 := ne_of_gt hH.valuePos_5
  have hLe_72 : 0 ≤ η / 4 := by linarith [hH.hValuePos_2]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.toNNRealInProof_6]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [ofApplyEqZero_4 _ hμ, hLe_72]
  rw [ofApplyEqLog_2 e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, hHNcard_2, hLam_59, hHLeMul, hLam_50, hLam_58⟩ := jLtExp_2 hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with hPInProof_3
    have hA0Impl : A ≠ 0 := by
      intro h0
      have := hH.rBound_4
      rw [h0] at this
      norm_num at this
    have hX : ofApply h η (matrixInProof_118 A f) (e.up π) j μ = A := by
      rw [ofApplyEqLog A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : ofApply h η (matrixInProof_118 A f) (e.lo π) j μ = 0 := by
      rw [ofApplyEqLog A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have hNeInProof : ¬ (t * A = t * 0) := by simp [ht0Impl, hA0Impl]
    rw [if_neg hNeInProof]
    have hk0Impl : (0 : ℝ) < k := by have := hH.powLeCur; exact_mod_cast (by omega : 0 < k)
    have hlam := hH.univIdentity
    have hLamEqPowBound := hH.powBoundInProof_15
    have hh : 0 < h := lt_of_lt_of_le htposImpl hH.wLeV
    have hsh : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have hGenIdentity : ((InjectiveElimCondition.existsMatrixTrace h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [InjectiveElimCondition.existsMatrixTrace, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have hvalImpl : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + InjectiveElimCondition.existsMatrixTrace h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, hsh, hGenIdentity, NNReal.coe_inv, NNReal.coe_mul, hlam]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := lamNonneg_3 hh hH.hValuePos_2 hLam_50 hLam_58 hHLeMul hLamEqPowBound
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [hvalImpl, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : ofApply h η (matrixInProof_118 A f) (e.up π) j μ = ofApply h η (matrixInProof_118 A f) (e.lo π) j μ := by
      rw [ofApplyEqLog A f hμ, ofApplyEqLog A f hμ]
      congr 1
      have hplImpl := hH.finsuppEqAdd π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hplImpl.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, ht0Impl, hLe_72]

end ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory
