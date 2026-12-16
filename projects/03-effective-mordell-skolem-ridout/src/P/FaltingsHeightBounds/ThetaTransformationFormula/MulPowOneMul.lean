module

public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem aevalIdentity_325 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem mulPowOneMul : ArithmeticAbelianHeightsCondition_391 := by
  intro hJImpl g M hM hM0Impl γ hγ σ ζ hζ
  obtain ⟨hTransApply_6, hTransApply_4, hTransApply_3, -, hτ⟩ := hJImpl g M hM hM0Impl γ hγ
  refine ⟨σ.trans hTransApply_6, fun c => ζ c * hTransApply_4 (σ c),
    fun c => by rw [mul_pow, hζ, hTransApply_3, one_mul], fun τ tendstoAtTop_25 => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ tendstoAtTop_25
  refine ⟨h, hh, fun k G hG => ?_⟩
  have hvalImpl : frameInProof_42 σ ζ (matrixInProof_70 γ τ) = fun i => h ^ frameInProof_22 g M i *
      frameInProof_42 (σ.trans hTransApply_6) (fun c => ζ c * hTransApply_4 (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [frameInProof_42, frameInProof_22, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [frameInProof_42, frameInProof_22, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [hvalImpl, aevalIdentity_325 _ hG]

end Arithmetic.AbelianHeights
