import P.PadicFrobeniusMethod.WeightSupportedMatrices.Chart
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubalgebraCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix Complex PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.L Filter Topology
variable {D : Dt} {s : submoduleInProof_7} {E : frameInProof s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}
  {Z Z' a : MatrixMvPolynomialCondition s.s.N ℂ} {Λ : ChevalleyGroups.LtImpl s.l} {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ}
variable {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P : Pt e}
theorem addBoundSel_2 : SubalgebraMatrixCondition_4 := fun _ _ gt addBound_2 matrixIdentityEqToP oneLtValuation D C g selImpl => by
  obtain ⟨c₁, h, h₁⟩ := addBound_2 D C g selImpl
  obtain ⟨c₂, -, h₂⟩ := matrixIdentityEqToP D C g selImpl
  obtain ⟨c₃, -, h₃⟩ := oneLtValuation g.tosubmoduleInProof_7
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 t3Impl univPiFinset => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (mulIdentity_32 G.1.2.2 fun z m => by rw [mulVecDotProductEq, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (matrixAevalIdentity B G A)
  refine h₃ p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 t3Impl univPiFinset r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end PureShimura.PowerSeriesExpansions.Q
