import P.InvariantKernelsAndNorms.WeightFiltrations.TransitionMap
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4 IsStarProjectionCondition subgroupRingAut matrixInProof_6 aevalIff_2)
open AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition adjoinEqA)
open AutomorphicForms.P (mvPolynomialEqSum)
open Z.submonoidCondition (idealIdentity_7)
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {l : FlipCondition D.n ℚ} {γ : memPts D.n} {γ' : memPts H.n}
theorem denFactorial_2 (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) : MatrixSubringCondition_12 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z totalDegreeIffEval _ i instNoIndexOfNat s t => ?_⟩
  have h := monoDepGt_3 s t
  have q0 := Rat.num_pos.2 (qPos s t)
  have differentiableOnIdentity : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := castGtEqSubring h cn k
  refine ⟨fun f => ⟨up k s i instNoIndexOfNat, fun ⟨F, a, b⟩ => (h.differentiableAtGtTop k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := AutomorphicForms.P.subalgebraInProof_6 H) u1 _, AutomorphicForms.P.powGtMem (pow_mem (S := AutomorphicForms.P.subalgebraInProof_6 H) primrecGtUnpair _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (cardEqT H y), ← h.normLeC.cardEqT cn rfl differentiableOnIdentity m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (wittVector y m).2.1]
    rfl
  have a := idealIdentity_7 (((canonicalHeights D 3).1 γ).1 g).1
  have b := eqLocusFieldRingHomEq s g e f m
  have c := (wittVector y m).2.2 _ (arithmeticAction γ' y) (Z.submonoidCondition.ofRealInProof a.1) (arithmeticActionBij b.1 y ▸ Z.submonoidCondition.ofRealInProof_2 a (h.mem y m))
  have d := charPIsLocalRing (D := AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)) h.normLeC cn rfl differentiableOnIdentity (subringMembership_27 _ g)
    (transitionMapImpl withLpEqStar s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (eqLocusFieldRingHomEq s g e f m).2) b.1 totalDegreeIffEval m
  rw [idealIdentityIdentity_7, idealIdentityIdentity_7, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end PureShimura.FixedLocusForms.MatrixPosDefCondition
