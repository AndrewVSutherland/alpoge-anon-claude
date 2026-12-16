import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem outHgood : GroundAvoidsCentersCondition_2 := by
  intro G hAnalyticAtLeMax hClosureMembership hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.endInProof, (∀ a ∈ M.idealMvPowerSeries γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ hRegIdentity hx
    obtain ⟨-, -, hPar, -⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM γ
    obtain ⟨existsNumberFieldSubalgebra, -, -⟩ := hClosureMembership L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.oneIdentity_45 G.aevalEqAlgebraMap w hRegIdentity, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hPar, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (existsNumberFieldSubalgebra ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have hyO : M.par (S.topInProof β) ∈ M.idealMvPowerSeries β := by rw [← M.topIdentity_4 β]; exact (hM.par (S.topInProof β)).1
  by_cases hy : w (M.par (S.topInProof β)) = 1
  · refine Or.inr (Or.inl (key (S.topInProof β) ?_ hy))
    rw [M.topIdentity_4 β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ hyO) hy⟩)

end Arithmetic.FunctionFieldCurves.LocalImpl
