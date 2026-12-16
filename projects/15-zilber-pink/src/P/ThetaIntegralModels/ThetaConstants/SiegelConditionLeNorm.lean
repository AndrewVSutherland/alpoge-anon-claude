module
public import P.ThetaIntegralModels.ThetaConstants.MultisetPiGtThree
public import P.ThetaIntegralModels.ThetaConstants.SumIdentity
public import P.ThetaIntegralModels.ThetaConstants.ContDiffOnFderiv
import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp
public import P.ThetaIntegralModels.ThetaConstants.GSortEquiv
import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

theorem normBoundInProof_28 {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : FactorialCondition_2 g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → ∃ a : CharZeroDerivationRankGermData g M, 1 / 2 ≤ ‖expInProof M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / factorialInProof_41 g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast factorialBound_12 g)
  have hC : MatrixMultisetCondition g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have hValuePos_26 : cexpInProof τ 0 (0 : Fin g → ℝ) = 1 := by simp [cexpInProof]
  have hw0 : prodInProof 0 (0 : Fin g → ℝ) = 1 := by simp [prodInProof]
  rw [hu, hValuePos_26, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have hcmImpl : 1 / 2 ≤ ‖prodCexp_3 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (prodCexp_3 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, hclImpl⟩ := sumIdentity_72 hM (0 : Fin g → ℤ)
  have hsum := hclImpl 0 τ hτ.1 0
  rw [hu] at hsum
  have hlev : ∀ c, prodCexp 0 M τ 0 c = expInProof M τ c := fun c => by
    rw [expInProof]
    exact (tsumCongrMultisetEq M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖expInProof M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖prodCexp_3 0 M τ 0 0‖ := hcmImpl
    _ = ‖∑ c, l c * expInProof M τ c‖ := by simp only [hsum, hlev]
    _ ≤ ∑ c, ‖l c‖ * ‖expInProof M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖expInProof M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖expInProof M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖expInProof M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖expInProof M τ c₀‖ := one_mul _

theorem siegelConditionLeNorm (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
      ∃ a : CharZeroDerivationRankGermData g M, c₀ ≤ ‖expInProof M τ a‖ := by
  obtain ⟨M₀, hOneBound_23⟩ := existsFactorialCondition g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM hM0Impl =>
    normBoundInProof_28 hM0Impl (hOneBound_23 M hM)⟩

end Arithmetic.AbelianHeights
