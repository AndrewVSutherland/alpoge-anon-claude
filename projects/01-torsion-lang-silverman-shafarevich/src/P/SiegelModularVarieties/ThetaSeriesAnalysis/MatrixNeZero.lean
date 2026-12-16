import P.SiegelModularVarieties.ThetaSeriesAnalysis.Submodule

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g M : ℕ} {w w' : submoduleInProof_9 g → ℝ} {f f' : submoduleInProof_9 g → ℂ} {n n' a b c : ℤ} {F F' : submoduleInProof_9 g → Pt g} {v : submoduleInProof_9 g}

namespace AlgebraicNumbersCondition

theorem matrixNeZero_48 (hvImpl : v ∈ mvPowerSeries g) (hB : (intermediateFieldPowerSeries M v).det ≠ 0) (h : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v : submoduleInProof_9 g => maxLeRange M v p) :
    (matrixInProof_32 M v).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  obtain ⟨N₁, N₂⟩ := nonnegativeBound_4 g
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ∑ p, x p • XXImpl M p v := ⟨_, rfl⟩
  have a : ∀ k, ‖Δ k‖ ≤ 1 / (nonnegativeInProof g : ℝ) ^ 4 * (nonnegativeInProof g ^ 2 * ∑ p, ‖Δ p‖) := fun k => by
    have b : Δ k + fderiv ℂ (maxLeRange M) v Δ k = 0 := by
      simpa [hΔ, vecMul, dotProduct, matrixInProof_32, mul_add, Finset.sum_add_distrib] using congrFun e k
    rw [eq_neg_of_add_eq_zero_left b, norm_neg, fderiv_pi fun p => (h p v hvImpl).1.differentiableAt]
    refine ((h k v hvImpl).2.2 Δ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rcases min_choice (matrixInProof_43 v p.1.1 p.1.1) (matrixInProof_43 v p.1.2 p.1.2) with m | m <;>
      rw [m, div_le_iff₀ (pow_pos (matrixPos_8 hvImpl _).1 2), mul_right_comm] <;>
      exact le_mul_of_one_le_left (norm_nonneg _) (zpow_ofNat (nonnegativeInProof g : ℝ) 2 ▸ (matrixPos_8 hvImpl _).2)
  have s := Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => a k
  have s0 : 0 ≤ ∑ p, ‖Δ p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have cd : ((Finset.univ : Finset (matrixInProof_34 g)).card : ℝ) ≤ g * g := by
    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp)
  rw [nsmul_eq_mul, ← mul_assoc (1 / _), show 1 / (nonnegativeInProof g : ℝ) ^ 4 * nonnegativeInProof g ^ 2 = 1 / nonnegativeInProof g ^ 2 by field_simp,
    one_div_mul_eq_div, ← mul_div_assoc, le_div_iff₀' (by positivity)] at s
  have s1 : ∑ p, ‖Δ p‖ = 0 := le_antisymm (not_lt.1 fun l => by
    nlinarith [le_of_mul_le_mul_right s l, g.cast_nonneg (α := ℝ)]) s0
  have t : Δ = isTranscendenceBasisEqTrdeg ((intermediateFieldPowerSeries M v)⁻¹ * sym x * (intermediateFieldPowerSeries M v)⁻¹ᵀ) := by
    have : sym x = ∑ p, x p • sym (Pi.single p 1) :=
      (congrArg submoduleInProof_100 (pi_eq_sum_univ' x)).trans (by simp only [map_sum, _root_.map_smul]; rfl)
    rw [hΔ, this, Matrix.mul_sum, Matrix.sum_mul]
    ext p
    simp [XXImpl, isTranscendenceBasisEqTrdeg, Matrix.sum_apply]
  have u : (intermediateFieldPowerSeries M v)⁻¹ * sym x * (intermediateFieldPowerSeries M v)⁻¹ᵀ = 0 := by
    have y : ((intermediateFieldPowerSeries M v)⁻¹ * sym x * (intermediateFieldPowerSeries M v)⁻¹ᵀ)ᵀ = (intermediateFieldPowerSeries M v)⁻¹ * sym x * (intermediateFieldPowerSeries M v)⁻¹ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, show (sym x)ᵀ = sym x from Matrix.ext (symEqTop x),
        Matrix.mul_assoc]
    have z := fun p => (congrFun t p).symm.trans (norm_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 s1 p (Finset.mem_univ p)))
    ext i j
    exact (le_total i j).elim (fun l => z ⟨(i, j), l⟩) fun l => (congrFun₂ y j i).trans (z ⟨(j, i), l⟩)
  have i := isUnit_nonsing_inv_det _ (Ne.isUnit hB)
  rw [((isUnit_iff_isUnit_det _).2 (isUnit_det_transpose _ i)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 i).mul_right_eq_zero] at u
  exact x0 (funext fun p => by simpa [sym, p.2] using congrFun₂ u p.1.1 p.1.2)

end AlgebraicNumbersCondition
end SiegelOptimalBounds.P
