import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Matrix
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FrameCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ProdUnivFourConsVal

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem castIdentity_60 (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem subringIdentity_39 (d : 2 ∣ r) (z : r ≠ 0) (s : subringMvPolynomial Ω) : ∃ Ω' M, subringMvPolynomial Ω' ∧ subringInProof_17 M ∧ normedFieldEqNorm r Ω' = M (normedFieldEqNorm r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := castIdentity_8 d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem normBoundInProof_250 (d : 2 ∣ r) (z : r ≠ 0) (s : subringMvPolynomial Ω) : ∃ (Ω' : _) (c : ℂ) (M : _), subringMvPolynomial Ω' ∧ subringInProof_17 M ∧ c ≠ 0 ∧
    normedFieldEqNorm r Ω' = c • M (normedFieldEqNorm r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), subringMvPolynomial Ω'' → subringInProof_17 M' → c' ≠ 0 →
      normedFieldEqNorm r Ω'' = c' • M' (normedFieldEqNorm r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ := {t | ∃ (Ω' : _) (c : ℂ) (M : _), subringMvPolynomial Ω' ∧ subringInProof_17 M ∧ c ≠ 0 ∧
    normedFieldEqNorm r Ω' = c • M (normedFieldEqNorm r Ω) ∧ t = ‖normedFieldEqNorm r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, subringInProof_17.ackMembership, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact low d z s'
  have valuationLePow : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' hValueNonneg_32 e' => ?_⟩
  have h : sInf N ≤ ‖normedFieldEqNorm r Ω''‖ := csInf_le valuationLePow ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero hValueNonneg_32 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem reduce (d : 2 ∣ r) (z : r ≠ 0) (s : subringMvPolynomial Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), mvPowerSeries Ω' ∧ subringInProof_17 M ∧ c ≠ 0 ∧ normedFieldEqNorm r Ω = c • M (normedFieldEqNorm r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := normBoundInProof_250 d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := mulLeCast g (Ω₁.map Complex.im) hs (1 / 2) (by norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := castIdentity_26 d z s₁ u
    obtain ⟨carrierInProof_26, M₃, s₃, m₃, e₃, i₃, r₃⟩ := subringIdentity_39 d z s₂
    obtain ⟨hSInf, c₄, M₄, s₄, m₄, n₄, hSInf_2, e₄⟩ := subringEqNorm d z s₃ i
    have := h hSInf c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) hSInf_2 (by rw [e₄, e₃, e₂]; rfl)
    rw [← castIdentity_60, ← i₃, Matrix.map_apply]
    have p : 0 < (carrierInProof_26 i i).im := s₃.2.diag_pos (i := i)
    have q : ‖carrierInProof_26 i i‖ ^ 2 = (carrierInProof_26 i i).re ^ 2 + (carrierInProof_26 i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖carrierInProof_26 i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := castIdentity_26 d z s₁ u
  obtain ⟨carrierInProof_26, M₃, s₃, m₃, e₃, i₃, r₃⟩ := subringIdentity_39 d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).fderivIdentity z
  refine ⟨carrierInProof_26, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m', inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, castIdentity_60]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (normedFieldEqNorm r Ω)))) = normedFieldEqNorm r Ω := congrArg (fun F : End ℂ _ => F (normedFieldEqNorm r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end ThetaConstants.K.frameInProof

end
