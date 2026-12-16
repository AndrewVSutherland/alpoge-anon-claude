module
public import P.EffectiveHeightBounds.KappaConstants.Kappa33
public import P.EffectiveHeightBounds.KappaConstants.MinpolyNatDegree

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem unfoldLe_8 (d : ℕ) : kappa32 d ≤ kappa3 d := by
  unfold kappa32 kappa3
  nlinarith

theorem numberFieldEqInfinitePlace : NumberFieldFinrankCondition_73 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, aevalInProof_80⟩ := minpolyNatDegree d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have differentiableOnEqExp : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (kappa32 d : ℝ) ≤ kappa3 d := by exact_mod_cast unfoldLe_8 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (kappa32 d * (1 + Real.log |(discr F : ℝ)|)) := aevalInProof_80 w
    _ ≤ Real.exp (logDiscr_4 F d) := by
        rw [Real.exp_le_exp, logDiscr_4]
        exact mul_le_mul_of_nonneg_right hC differentiableOnEqExp

end Arithmetic.Roth.Subspace
