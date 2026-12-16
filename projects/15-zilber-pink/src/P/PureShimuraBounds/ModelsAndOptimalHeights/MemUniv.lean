import P.PureShimuraBounds.ModelsAndOptimalHeights.ElimCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ForAllDataFrameCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpForallMemRange2
import P.PureShimuraBounds.AlgebraicPointConditions.AckAckMonoLeft

set_option autoImplicit false
namespace PureShimuraBounds.SubgroupEqDivIffTheory.EvalSubmoduleCondition
open PureShimura

theorem memUniv (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (a : RelativeFormImpl) (b : CoeffCondition) : ForAllDataFrameCondition_4 :=
    fun n L J M s m smImpl M0 M3Impl l r θ ζ finsuppAntidiagIffDegree => by
  have modelInProof_6 := F.T2Impl.modelInProof_11 finsuppAntidiagIffDegree (sBound_7 s)
  have e : SubmoduleSpanCondition_10 L J θ M fun ω => ackermannBound (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = fixedFieldMemIcc Γ W → fixedFieldMemIcc (congruenceSubgroup L J M) S = S := by
      rintro W rfl
      exact mvPolynomialInProof_2.inrBoundIdentity.2 fun γ h => mvPolynomialInProof_2.inrBoundIdentity.1 (mvPolynomialInProof_2.equivMulRight (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m smImpl M0 M3Impl l r θ ζ finsuppAntidiagIffDegree).2 Γ (Q.isIntegralDistinct (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := CutOutOverIntegers L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => Comp L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m smImpl M0 M3Impl l r θ ζ finsuppAntidiagIffDegree, e, Q.H.htsImpl (D := ⟨n, L, J, m⟩) lv fr ho isHomogeneousIdentity evalEqOne n1 smImpl.1 M0 modelInProof_6 (a n L J M (ackermannBound s) m
    ⟨smImpl.1.trans (sBound_7 s), fun i j k => (smImpl.2 i j k).trans (by exact_mod_cast sBound_7 s)⟩ M0 M3Impl (l.trans (sBound_7 s)) r θ ζ modelInProof_6) e⟩
end PureShimuraBounds.SubgroupEqDivIffTheory.EvalSubmoduleCondition
