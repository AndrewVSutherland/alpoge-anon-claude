import P.MilnorWoodMethod.LaurentPlaneModels.ContinuousOnGtUniv

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : ComputableIrreducibleCondition k d}

theorem powEqEval_2 (hF : SubalgebraCoeffConditionCondition) (hD : SubalgebraCoeffConditionCondition_2) (hA : OrderEncardCondition A γ) (hk : 0 < k) (hu : CoeffConditionCondition φ f u)
    {b e : Fin k → A} (hb : BijectiveOfRealCondition φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (pts φ T).ncard = k → cardEqT φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * cardEqT φ b T = c * (orderEqLeadingCoeff u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := existsSpace hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, baseChangeInProof_6, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, hcImpl⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * orderEqLeadingCoeff u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := baseChangeInProof_6 b e M T he
      rw [hg T (H.ptsEqCard hT), hcImpl T (H.ptsEqCard hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (monicInProof_2 _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [hcImpl T (H.ptsEqCard hT), ← mul_assoc, h₂]

theorem detNeZero_19 (hF : SubalgebraCoeffConditionCondition) (hA : OrderEncardCondition A γ) (hk : 0 < k) (hu : CoeffConditionCondition φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := existsSpace hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := injectiveEqPts hk (H.ptsEqCard hT)
  have hm : ∀ i, w i ∈ pts φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (matrixEqDet_3 hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end Arithmetic.MilnorWood.PointedCurveAlgebra
