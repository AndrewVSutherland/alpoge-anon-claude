import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck2

set_option autoImplicit false
namespace SiegelOptimalBounds.U
open SiegelModularVarieties

theorem mvPolynomialLeFinrank (key : hImageDisjoint) (lv : SubringSubCondition) (par : SubringContainsSpecialLinear_3) (down : SubringContainsSpecialLinear_2) (traceIdentity_3 : SubringContainsSpecialLinear_4) (completeSpaceCoeMemConnected : SubringRangeCastCondition) (cut : SubringContainsSpecialLinear) (good : SubMembershipValuationCondition) (schemeSetting_2 : ValuationConditionSubmoduleCondition) (algebraMapIdentity_3 : DifferentiableOnBallCondition_2) :
    PureShimuraBounds.B.ElimInrAckCondition := fun g M hM hd => by
  obtain ⟨bM, intermediateFieldInProof_7⟩ := containsSpecialLinearLeM hM hd
  obtain ⟨analyticAtInProof, eq, -⟩ := completeSpaceCoeMemConnected.1 g M 0 hM hd
  have b1Impl : E 1 M ≤ zilberPinkHeightsIdentity M := (ackBound_10 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := traceIdentity_3 g M _ (fun e => ack 6 (e + M + 40)) analyticAtInProof eq ((bM.E 1).mono b1Impl)
    ((integralBoundEqMin bM (Le.pow (Le.subInProof_2 le_rfl) (Le.mul Le.ackBound (Le.subInProof_2 intermediateFieldInProof_7)))).trans b1Impl)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (ackInProof_3 key lv par down completeSpaceCoeMemConnected hM hd)
  have valuationLtOne := good g M hM hd
  have t' := algebraMapIdentity_3 g M _ (cardLeMinpoly _ (valuationLtOne.low.trans valuationLtOne.le.1)) (schemeSetting_2 g M _ valuationLtOne)
  rw [addIdentity_3, addIdentity_3] at t'
  refine ⟨analyticAtInProof, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[zilberPinkHeightsIdentity M + 2] (δ + zilberPinkHeightsIdentity M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ zilberPinkHeightsIdentity M := (rBound 1 M).trans b1Impl
    have it : ∀ y, ContainsSpecialLinearImpl y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y hEdivLtOfLtMulIdentity my n => by
      induction n with
      | zero => exact A.subInProof_2 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.E1Impl hEdivLtOfLtMulIdentity (A.analyticAtIdentity hEdivLtOfLtMulIdentity (Le.add (Le.add (Le.subInProof_2 ih) (Le.subInProof_2 (A.subInProof_2 my))) Le.ackBound)).polynomialIdentityAckLeAck
    have my : M ≤ δ + zilberPinkHeightsIdentity M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.analyticAtIdentity (bM.mono my) (Le.pow (Le.subInProof_2 (it _ (bM.mono my) my (zilberPinkHeightsIdentity M + 2))) (Le.ackBound (a := 2)))
    refine h1.trans ?_
    have powBoundCastInjective : ContainsSpecialLinearImpl (δ + M) := bM.mono (Nat.le_add_left _ _)
    have hAddEqLeAddLeft_2 : A 0 (δ + M) 3 (zilberPinkHeightsIdentity M) := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 (A.subInProof_2 (Nat.le_add_left M δ))) Le.ackBound)).polynomialIdentityAckLeAck
    have h2 : A 0 (δ + M) 5 (δ + zilberPinkHeightsIdentity M + 1 + (5 * (zilberPinkHeightsIdentity M + 2) + 2)) :=
      A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.add (Le.subInProof_2 (A.subInProof_2 (Nat.le_add_right δ M))) (Le.subInProof_2 hAddEqLeAddLeft_2)) Le.ackBound)
        (Le.add (Le.mul Le.ackBound (Le.add (Le.subInProof_2 hAddEqLeAddLeft_2) Le.ackBound)) Le.ackBound))
    generalize δ + zilberPinkHeightsIdentity M + 1 + (5 * (zilberPinkHeightsIdentity M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := powBoundCastInjective; omega⟩
    rw [hw] at h2 ⊢
    refine ackBound_19 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackBound_19 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have powBoundCastInjective : ContainsSpecialLinearImpl (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (integralBoundEqMin bM (Le.pow (Le.subInProof_2 le_rfl) (Le.mul Le.ackBound (Le.subInProof_2 intermediateFieldInProof_7)))).trans ((ackBound_10 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (ackBound_19 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W analyticAtInProof (A.factorialBound powBoundCastInjective) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.expIdentity_5 powBoundCastInjective le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end SiegelOptimalBounds.U
