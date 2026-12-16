module

public import P.RationalPointApproximation.PlaceApproximation.IsoToF
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation.PureBotLeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem existsRangeStep {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → StepCondition z a →
      B.T.BoundedDegreeImpl ((B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.isUnitIffEval z).pt.1 φ := by
  set v := (B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation with hvImpl
  refine ⟨2 * a + valuationLePow h, fun z hfin hz => ?_⟩
  have hPrimrecSuccIdentity_3 : Λ ∈ B.T.C Unit := B.T.L_le_C _ h.1
  have hClosedIdentity_3 : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem
    simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using h0
  have hRangeStepIdentity := v.isLUB_realizeFiltration z hfin
  have hGrpOverEqPure : ∀ S, v.realize S ∈ B.T.C Unit := fun S => (v.pure S).1
  have hDistEqMetric : ∀ S, v.realize S ≤ v.T.o := fun S => by
    simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using (v.pure S).2.1
  have derivInProof_3 : (v.realizeFiltration z).pt.1 ∈ B.T.L Unit := (v.realizeFiltration z).pt.2
  have hXC : (v.realizeFiltration z).pt.1 ∈ B.T.C Unit := B.T.L_le_C _ derivInProof_3
  have hlowImpl : B.T.scale a Λ ≤ (v.realizeFiltration z).pt.1 := by
    apply hRangeStepIdentity.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.subIdentity_2, neg_neg]
    rfl
  have hupImpl : (v.realizeFiltration z).pt.1 ≤ B.T.scale (-a) Λ := by
    apply hRangeStepIdentity.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.subEqBot]
      change B.T.scale (-β) ⊥ ≤ B.T.scale (-a) Λ
      rw [ArithmeticProofFramework.ClosedSubmoduleSystem.subEqBot_4]
      exact bot_le
    · push_neg at hβ
      change B.T.scale (-β) (v.realize (z.step β)) ≤ B.T.scale (-a) Λ
      exact ((ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (-β) (hGrpOverEqPure _) hPrimrecSuccIdentity_3).2 (hDistEqMetric _)).trans
        (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3)
  have hY : (v.isUnitIffEval z).pt.1 = B.T.scale z.firstMoment (v.realizeFiltration z).pt.1 := v.negNegPreStepEq z
  have hm := abs_le.1 (ArithmeticProofFramework.ResidueGeometry.StepCondition.filterLeB hz v.totalRank_eq_one).2
  have hΛ := boundedDegree_63 h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.scale (2 * a + valuationLePow h) B.T.o ≤ B.T.scale (z.firstMoment + a + valuationLePow h) B.T.o :=
          ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hClosedIdentity_3
      _ = B.T.scale z.firstMoment (B.T.scale a (B.T.scale (valuationLePow h) B.T.o)) := by
          rw [ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hClosedIdentity_3, ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ (B.T.scale_mem_C _ _ hClosedIdentity_3)]
      _ ≤ B.T.scale z.firstMoment (B.T.scale a Λ) :=
          (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (B.T.scale_mem_C _ _ (B.T.scale_mem_C _ _ hClosedIdentity_3)) (B.T.scale_mem_C _ _ hPrimrecSuccIdentity_3)).2
            ((ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (B.T.scale_mem_C _ _ hClosedIdentity_3) hPrimrecSuccIdentity_3).2 hΛ.1)
      _ ≤ B.T.scale z.firstMoment (v.realizeFiltration z).pt.1 :=
          (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (B.T.scale_mem_C _ _ hPrimrecSuccIdentity_3) hXC).2 hlowImpl
  · calc B.T.scale z.firstMoment (v.realizeFiltration z).pt.1 ≤ B.T.scale z.firstMoment (B.T.scale (-a) Λ) :=
          (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ hXC (B.T.scale_mem_C _ _ hPrimrecSuccIdentity_3)).2 hupImpl
      _ ≤ B.T.scale z.firstMoment (B.T.scale (-a) (B.T.scale (-valuationLePow h) B.T.o)) :=
          (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (B.T.scale_mem_C _ _ hPrimrecSuccIdentity_3) (B.T.scale_mem_C _ _ (B.T.scale_mem_C _ _ hClosedIdentity_3))).2
            ((ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ hPrimrecSuccIdentity_3 (B.T.scale_mem_C _ _ hClosedIdentity_3)).2 hΛ.2)
      _ = B.T.scale (z.firstMoment + -a + -valuationLePow h) B.T.o := by
          rw [ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hClosedIdentity_3, ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ (B.T.scale_mem_C _ _ hClosedIdentity_3)]
      _ ≤ B.T.scale (-(2 * a + valuationLePow h)) B.T.o := ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hClosedIdentity_3

end ArtinLSeries.PlaceApproximation.PureBotLeTheory
