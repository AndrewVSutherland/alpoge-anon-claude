import P.SiegelModularVarieties.TangentSpaceHeights.GermPosLog
import P.SiegelModularVarieties.TangentSpaceHeights.PosLogBi
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas OptimalSubvarieties.ThetaGaloisOrbits
variable {g M : ℕ}

theorem wittVectorIdentity_23 : @tendstoGtAtTop_2 g = logBound_4 := by
  funext M τ c z
  rw [tendstoGtAtTop_2, inrInl_20, logBound_4, addBoundGt, intermediateFieldEqInr]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, matrixMatrixEq, subringInProof_20, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem uniformBoundsAddApply : SpanBoundMvPolynomialCondition := fun g M h4 h a b c d e => by
  rw [wittVectorIdentity_23]
  exact uniformBounds_35 (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, subringInProof_20]; omega

theorem zBoundUnfold : ThetaGaloisOrbits.MvPolynomialSpanBoundCondition := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := evalEqDerivation h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := zBound_2 h4 h Z c₀ c₁
  unfold derivLogDeriv hasDerivAtGtEval
  rw [wittVectorIdentity_23]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem impUnfold : AbsoluteValueMvPolynomialCondition_2 := fun g M h4 h => (expEqSum h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold derivLogDeriv
  rw [wittVectorIdentity_23]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end OptimalSubvarieties.InrInlCondition
