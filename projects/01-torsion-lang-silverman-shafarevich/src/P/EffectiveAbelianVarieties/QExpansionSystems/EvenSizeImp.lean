import P.EffectiveAbelianVarieties.QExpansionSystems.EvenSize
import P.EffectiveAbelianVarieties.QExpansionSystems.FoundationsLemmas2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

open MeasureTheory

theorem evenSizeImp : MvPolynomialIsWeightedHomogeneous_2 := by
  refine fun g M => (evenSize g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (aevalInProof_12 M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (differentiableGt τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * aevalInProof_12 M τ.1 G z = 0 := by simpa [aevalInProof_12] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, univIccAeval, univIcc, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end ExplicitAbelianVarieties
