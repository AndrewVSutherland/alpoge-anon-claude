import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqDet

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.subgroupInProof_19
open SiegelModularVarieties Matrix Complex SiegelModularVarieties.SequenceOfBlowupsCondition.DiteEqRightMulVecTransposeTheory SiegelOptimalBounds SiegelOptimalBounds.P SiegelOptimalBounds.P.M
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11)

theorem nz (mvPolynomialSubring : ProdSymCondition) : subgroupInProof_19 := by
  intro g M hM v hvImpl z α hα hz h
  have hΛ : iteratedTower 2 (g + 8) ≤ M / 2 := by
    have : 2 * iteratedTower 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((xBound 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ comapIffValuation α + comapIffValuation b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (mvPolynomialSubring g (M / 2) α b [] hΛ hα (by simp) v hvImpl).2.1
  have t : ∀ F, intermediateFieldInProof M 0 0 F v = smImpl (M / 2) 0 0 F v := fun F => by
    unfold intermediateFieldInProof; congr <;> funext j <;> simp
  have e : smImpl (M / 2) α b (fun _ => 1) v = ex (comapIffValuation α ⬝ᵥ sym v *ᵥ comapIffValuation α / 2 + comapIffValuation α ⬝ᵥ comapIffValuation b) *
      intermediateFieldInProof M 0 0 (ez ((2 * Real.pi * I) • (sym v *ᵥ comapIffValuation α + comapIffValuation b))) v := by
    rw [t, expIdentity_53, expIdentity_53, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : comapIffValuation (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show comapIffValuation (mvPolynomialEqDet (M / 2) α n) = comapIffValuation α + comapIffValuation (mvPolynomialEqDet (M / 2) 0 n) from funext fun j => by simp [comapIffValuation, mvPolynomialEqDet], c0]
    generalize comapIffValuation (mvPolynomialEqDet (M / 2) 0 n) = w
    simp only [ez, ex, canonicalHeightsEqSym, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, dotProductMulVecDotProductCommEq (symIsSymm_2 v) (comapIffValuation α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end MixedSiegelBounds.C.subgroupInProof_19
