import P.PureShimuraBounds.CongruenceSpans.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius
variable (F : ℕ → ℕ)
def FiniteDimensionalFinrankCondition_2 : Prop := CharZeroCondition_7 fun T m R => ∀ (ξ x : T.X) (g h : T.R), GeneralPositionImpl ξ → h ∈ T.aevalEqU m.Γ → T.ev x h ≠ 0 →
  SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (T.ev ξ g / T.ev ξ h) → SubmoduleMatrixCondition ℂ (F R) (inlEqPow m x) (T.ev x g / T.ev x h)
def AlgebrCondition : Prop := CharZeroCondition_7 fun T m R => ∀ x I τ f b, elimInProof_4 m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → inrInl m x I τ → SubringMonoCondition m R f →
  IsAlgebraicSubringCondition (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def SubringSubCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) R (E : Finset T.R), (∀ f ∈ E, SubringMonoCondition m R f) →
  ∃ A, HeckeFrobenius.subringInProof m A ∧ (∀ f ∈ E, f ∈ T.aevalEqU A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end PureShimuraBounds.M
