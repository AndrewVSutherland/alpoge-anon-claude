import P.SiegelThetaBounds.MonodromyBounds.OfNatLeNatCastNatAbs
import P.SiegelThetaBounds.MonodromyBounds.ElimGt
import P.SiegelThetaBounds.MonodromyBounds.IdealIdentityCardMap
import P.SiegelThetaBounds.MonodromyBounds.FinrankCard
import P.SiegelThetaBounds.MonodromyBounds.HaMem
import P.SiegelThetaBounds.MonodromyBounds.CoefficientNorm
import P.SiegelThetaBounds.MonodromyBounds.PropGramCardMap

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H.G
open PureShimura PureShimura.H PureShimura.MonodromyBounds PureShimuraBounds.K PbImpl Ab
theorem cartanMatrixIdentity : CanonicalHeightsSubmonoidCondition := fun ch auImpl lv addBound_3 dimInProof_3 dimInProof_2 algebraMapIdentity_3 grImpl D R c₀ h l => by
  have z := zzImpl h
  have b := ValInvImpTheory.factorialBound h.factorialBound (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (sAImpl b).mvPolynomialInProof_3 99 → Le R 120 P := fun p q => ⟨_, q.trans (ValInvImpTheory.addIdentity_4.le.trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))), p⟩
  have := z.nonnegativeInProof
  have := z.dt
  have : mulIdentity (sAImpl b) c₀ 0 := ⟨ValInvImpTheory.powIdentity_2 (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := langSilvermanConjectureCanonical (grImpl (Fin D.n × Fin D.n) _ (ValInvImpTheory.factorialBound b (j := 1)) (subgroupEquivEval (sAImpl b) _ 1))
  have : mulIdentity (sAImpl b) g 9 := ⟨g1.trans (ValInvImpTheory.addIdentity_4.le.trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))⟩
  have : mulIdentity (sAImpl b) (Module.finrank ℝ (FlipCondition D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact subgroupEquivEval _ _ _⟩
  obtain ⟨u, u1, primrecGtUnpair⟩ := z.us
  have : mulIdentity (sAImpl b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := coefficientNormInProof_15 z
  obtain ⟨p, _, p2⟩ := elimGt_9 lv z
  obtain ⟨t, _, t2⟩ := idealIdentityCardMap z
  obtain ⟨n, _, n2Impl⟩ := coefficientNormInProof_11 (s := sAImpl b) lv (finrankCard D) g2
  obtain ⟨k, _, k2Impl⟩ := propGramCardMap (s := sAImpl b) (c₀ := c₀) addBound_3 algebraMapIdentity_3 e2 (zeroAddMulOne primrecGtUnpair) p2 (coefficientNormPolynomialCondition ch auImpl z) n2Impl
  exact ⟨le e2 (subgroupEquivEval _ _ _), le (finrankCard D) (subgroupEquivEval _ _ _), le (posGramMap g2) (subgroupEquivEval _ _ _), le (genMulMembership_2 lv valuationEqOne_5 subIdentityEval (finrankCard D) t2) (subgroupEquivEval _ _ _),
    le (haMem lv dimInProof_3 dimInProof_2 (OfRealHomEqCoeDiagonalMulVecSingleTheory.mulIdentityDet D)) (subgroupEquivEval _ _ _), le (zeroAddMulOne primrecGtUnpair) (subgroupEquivEval _ _ _), le k2Impl (subgroupEquivEval _ _ _)⟩
end PureShimuraBounds.H.G
