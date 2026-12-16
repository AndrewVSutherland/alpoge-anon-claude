module

public import P.RationalPointApproximation.StepIntegrals.PrimesSubCondition
public import P.RationalPointApproximation.StepIntegrals.DistIdentity
public import P.RationalPointApproximation.StepIntegrals.StepCondition

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem distIdentity_22 {A : ArithmeticGaussianGeometry} (h : PreservesStepJoinsAtPrimes A) (ℓ : Nat.Primes) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration)
    (hx' : x'.IsFinitelySupportedFiltration) : dist ((A.pl ℓ).isUnitIffEval (A.F x)) ((A.pl ℓ).isUnitIffEval (A.F x')) = dist (A.F x).shiftByNegFirstMoment (A.F x').shiftByNegFirstMoment := by
  have hex : ∀ {a b : A.M.F}, ValuationSubringOverCondition_2.StepCondition_8 A a → ValuationSubringOverCondition_2.StepCondition_8 A b → ∀ c c',
      (A.pl ℓ).realize (a.step c ⊔ b.step c') = (A.pl ℓ).realize (a.step c) ⊔ (A.pl ℓ).realize (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.realize_eq_pl] using e
  have ha : ValuationSubringOverCondition_2.StepCondition_8 A (A.F x).shiftByNegFirstMoment := fun c => ValuationSubringOverCondition_2.stepCondition_15 hx _
  have hb : ValuationSubringOverCondition_2.StepCondition_8 A (A.F x').shiftByNegFirstMoment := fun c => ValuationSubringOverCondition_2.stepCondition_15 hx' _
  show dist ((A.pl ℓ).realizeFiltration (A.F x).shiftByNegFirstMoment) ((A.pl ℓ).realizeFiltration (A.F x').shiftByNegFirstMoment) = _
  have evalBoundInProof : ∀ y z : A.M.F, dist ((A.pl ℓ).realizeFiltration y) ((A.pl ℓ).realizeFiltration z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).lipschitzWithInProof_5.dist_le_mul y z
  refine le_antisymm (evalBoundInProof _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, uniformPointsSucc⟩ := ValuationSubringOverCondition_2.rangeStrictBound (A.pl ℓ).totalRank_eq_one ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, dbImpl⟩ := ValuationSubringOverCondition_2.rangeStrictBound (A.pl ℓ).totalRank_eq_one hb (ε := ε / 4) (by positivity)
  have e := ValuationSubringOverCondition_2.distIdentity_87 (A.pl ℓ) fa fb (hex pa pb)
  have l1 := evalBoundInProof (A.F x).shiftByNegFirstMoment a'
  have l2Impl := evalBoundInProof (A.F x').shiftByNegFirstMoment b'
  have t1 := dist_triangle4 (A.F x).shiftByNegFirstMoment a' b' (A.F x').shiftByNegFirstMoment
  have t2 := dist_triangle4 ((A.pl ℓ).realizeFiltration a') ((A.pl ℓ).realizeFiltration (A.F x).shiftByNegFirstMoment) ((A.pl ℓ).realizeFiltration (A.F x').shiftByNegFirstMoment)
    ((A.pl ℓ).realizeFiltration b')
  have c1 := dist_comm ((A.pl ℓ).realizeFiltration a') ((A.pl ℓ).realizeFiltration (A.F x).shiftByNegFirstMoment)
  have c2 := dist_comm b' (A.F x').shiftByNegFirstMoment
  linarith

end ZeroFreeHalfPlane
