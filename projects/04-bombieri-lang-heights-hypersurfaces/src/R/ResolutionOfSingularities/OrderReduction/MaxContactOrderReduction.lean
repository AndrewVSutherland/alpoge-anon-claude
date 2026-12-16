import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.OrderCertificate
import R.ResolutionOfSingularities.OrderReduction.MaxContactResolution
import R.ResolutionOfSingularities.OrderReduction.SmoothDivisorReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace MaxContactFunctoriality

theorem isOrderReduction_maxContact_of_descentHypotheses
    (hinv : ComapIsoInvariance.{u}) (P Q : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (L L' : PrincipalizationAssignment.{u})
    (hdimlink : ∀ a b : ℕ, a < b → P b → Q a)
    (hlowImpl : IsMaxOrderReduction Q L L')
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) L)
    (hstar : MaxContactCoverProperties hinv P A)
    (hdes : DescentHypotheses hinv P A L) :
    IsOrderReduction P (maxContactPrincipalization hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, base_change_strict := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, resolvesImpl := ?_, smooth_pullback := ?_,
      smooth_pullback_strict := ?_, trivial_of_coSupport_empty := ?_ }
  · intro T hvImpl hdim hO i hi
    exact orderCertificate_of_orderAt_le_mult hinv P A L hstar hdes T hvImpl hdim
      ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) i hi
  · intro T hvImpl hdim hO K _ _ f E' hBEImpl hV' hP' hO'
    have hValuationIdentityIdentity : ∀ x : ↥((T.baseChangeImpl K f).withBoundary E').scheme,
        orderAt ((T.baseChangeImpl K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedIdealWithBoundary.isOrderBoundedByMult_iff ((T.baseChangeImpl K f).withBoundary E')).mp hO' x
      rwa [MarkedIdealWithBoundary.withBoundary_mult, MarkedIdealWithBoundary.baseChange_mult] at h
    exact hdes.base_change T hvImpl hdim ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) K f E' hBEImpl hV'
      hP' hValuationIdentityIdentity
  · intro T hvImpl hdim hO K _ _ f E' hBEImpl hV' hP' hO'
    have hValuationIdentityIdentity : ∀ x : ↥((T.baseChangeImpl K f).withBoundary E').scheme,
        orderAt ((T.baseChangeImpl K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedIdealWithBoundary.isOrderBoundedByMult_iff ((T.baseChangeImpl K f).withBoundary E')).mp hO' x
      rwa [MarkedIdealWithBoundary.withBoundary_mult, MarkedIdealWithBoundary.baseChange_mult] at h
    exact hdes.base_change_strict T hvImpl hdim ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) K f E' hBEImpl
      hV' hP' hValuationIdentityIdentity
  · intro T hvImpl hdim hO hbdry hmult Y q e _ hq hsmImpl J hJvImpl hJdImpl hJi
    exact isPushforward_of_isSmoothDivisor hinv P Q A L L' hstar hdes hdivImpl hlowImpl hdimlink T hvImpl hdim hO
      hbdry hmult Y q e hq hsmImpl J hJvImpl hJdImpl hJi
  · intro T hvImpl hdim hO i hi x
    exact orderAtLeMult hinv P A L hdes T hvImpl hdim ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) i hi x
  · intro T hvImpl hdim hO i hi
    exact center_support_nonempty hinv P A L hstar hdes T hvImpl hdim
      ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) i hi
  · intro T hvImpl hdim hO
    exact isResolution_of_orderAt_le_mult hinv P A L hstar hdes T hvImpl hdim
      ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO)
  · intro T hvImpl hdim hO Y q g _ hq E' hBEImpl hV' hP' hO'
    have hmult : ((T.pullbackAlong Y q g).withBoundary E').mult = T.mult :=
      (MarkedIdealWithBoundary.withBoundary_mult (T.pullbackAlong Y q g) E').trans
        (T.pullbackAlong_mult Y q g)
    have hValuationIdentityIdentity : ∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedIdealWithBoundary.isOrderBoundedByMult_iff ((T.pullbackAlong Y q g).withBoundary E')).mp hO' x
      rwa [hmult] at h
    exact hdes.smooth_pullback T hvImpl hdim ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) Y q g hq E' hBEImpl
      hV' hP' hValuationIdentityIdentity
  · intro T hvImpl hdim hO Y q g _ _ hq E' hBEImpl hV' hP' hO'
    have hmult : ((T.pullbackAlong Y q g).withBoundary E').mult = T.mult :=
      (MarkedIdealWithBoundary.withBoundary_mult (T.pullbackAlong Y q g) E').trans
        (T.pullbackAlong_mult Y q g)
    have hValuationIdentityIdentity : ∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (MarkedIdealWithBoundary.isOrderBoundedByMult_iff ((T.pullbackAlong Y q g).withBoundary E')).mp hO' x
      rwa [hmult] at h
    exact hdes.smooth_pullback_strict T hvImpl hdim ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) Y q g hq
      E' hBEImpl hV' hP' hValuationIdentityIdentity
  · intro T hvImpl hdim hO hemp
    exact length_eq_zero_of_orderAtLeastLocus_eq_empty hinv P A T hvImpl hdim
      ((MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hO) hemp

theorem isOrderReductionGtMaxContact
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L L' : PrincipalizationAssignment.{u})
    (hlowImpl : IsMaxOrderReduction (fun d => d < n) L L')
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hstar : MaxContactCoverProperties hinv (fun d => d ≤ n) A)
    (hdes : DescentHypotheses hinv (fun d => d ≤ n) A L) :
    IsOrderReduction (fun d => d ≤ n) (maxContactPrincipalization hinv A) L :=
  isOrderReduction_maxContact_of_descentHypotheses hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) hlowImpl hdivImpl hstar hdes

end MaxContactFunctoriality

end FunctorialResolution
