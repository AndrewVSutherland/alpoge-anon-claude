import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ArctanCastAdd
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqAeval

set_option autoImplicit false
namespace PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory

theorem ackMembershipForAllData (logHeightBound : IsAlgClosedMvPolynomialCondition) : MatrixDimContainsSpecialLinear := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := univMembershipExp (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := a4Impl ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, l2Impl, expLeNorm, logLeMul, addBound_3⟩ := sMemEval SiegelOptimalBounds.BallEvalCondition_2.smoothIdealSubring SiegelOptimalBounds.BallEvalCondition_2.cardCondition_17 SiegelOptimalBounds.BallEvalCondition_2.idealIffMono logHeightBound
    (h.up (fun _ => id) (by omega) (SiegelOptimalBounds.DeprecatedContDiffTheory.casesOnInProof h.mvPolynomialMemP (by omega)))
    (SiegelOptimalBounds.BallEvalCondition_2.flatMapPull _ _ (A 3 R) (by omega) (by rw [cardIdentity_98, cd]; omega)
      (((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 _ _ _ 0).2.2.2.2.2.2.1 (contDiffMembership id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := SiegelOptimalBounds.BallEvalCondition_2.cardEquiv _ L 14 _ (by omega) (by norm_num) l2Impl (leRfl_10 expLeNorm (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, evalEqZero_11 id, by omega, hK, h.analyticAtGtPolynomial.continuous, injectiveInProof_135, h.coeffIffRange,
    fun i => i.rec logLeMul fun p => addBound_3 p.1 p.2⟩

end PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory
