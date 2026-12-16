import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.NatCastSumXMulPderivTheory
open GenusImpl

theorem valueIdentity_26 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : IsHomogeneousSupportCondition δ Δ) {K : Type} [Field K]
    (a : K) (G : SubfieldWittVectorCondition K) : valueImpl Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * valueImpl Δ G := by
  unfold valueImpl
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdegImpl]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem valueNeZero_188 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : IsHomogeneousSupportCondition δ Δ)
    {K : Type} [Field K] [CharZero K] (G : SubfieldWittVectorCondition K) (hG : G.IsHomogeneous δ) (hs : IsSmoothFormImpl G) :
    valueImpl Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have hmapImpl : valueImpl Δ (map (algebraMap K L) G) = algebraMap K L (valueImpl Δ G) := by
    unfold valueImpl
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, evalPderiv_4⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [hmapImpl, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun evalPderiv_4 i
    simp only [evalLeUniv, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have hValueNonneg : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left hValueNonneg

end Arithmetic.MilnorWood.PlaneCurves.NatCastSumXMulPderivTheory
