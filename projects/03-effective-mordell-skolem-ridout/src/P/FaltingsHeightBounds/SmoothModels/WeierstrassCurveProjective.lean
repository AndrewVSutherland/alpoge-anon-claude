import P.FaltingsHeightBounds.SmoothModels.ArithmeticAbelianHeightsCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Dual

open AlgebraicGeometry NumberField Neron AlgebraicNumberSetting AllData ChartsAndUniformization

namespace ArithmeticAbelianHeightsCondition_70

def algebraicNumbers_13 : AlgebraicNumbers := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : AlgebraicNumbers) (by norm_num : 0 < 3))

theorem algebraicNumbersIdentity_10 : algebraicNumbers_13 ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : AlgebraicNumbers) (by norm_num : 0 < 3))

abbrev intermediateFieldAdjoin_16 : snocLast := IntermediateField.adjoin ℚ {algebraicNumbers_13}

instance : NumberField intermediateFieldAdjoin_16 where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic algebraicNumbers_13).isIntegral

def fieldEqRange : intermediateFieldAdjoin_16 := ⟨algebraicNumbers_13, IntermediateField.mem_adjoin_simple_self ℚ algebraicNumbers_13⟩

theorem powIdentity_701 : fieldEqRange ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact algebraicNumbersIdentity_10.trans (map_ofNat (algebraMap intermediateFieldAdjoin_16 AlgebraicNumbers) 28).symm

def isIntegralOfPow : 𝓞 intermediateFieldAdjoin_16 :=
  ⟨fieldEqRange, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [powIdentity_701]
    have pointsInProof_14 := (28 : 𝓞 intermediateFieldAdjoin_16).isIntegral_coe
    rwa [map_ofNat] at pointsInProof_14⟩

theorem powIdentity_1112 : isIntegralOfPow ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact powIdentity_701

def weierstrassCurveProjective_2 : WeierstrassCurve.Projective (𝓞 intermediateFieldAdjoin_16) := ⟨isIntegralOfPow, 0, 1, 0, 0⟩

theorem oneIdentity_97 : weierstrassCurveProjective_2.Δ = 1 := by
  have h := powIdentity_1112
  simp only [weierstrassCurveProjective_2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def weierstrassCurveProjective : WeierstrassCurve.Projective intermediateFieldAdjoin_16 :=
  weierstrassCurveProjective_2.map (algebraMap (𝓞 intermediateFieldAdjoin_16) intermediateFieldAdjoin_16)

instance : weierstrassCurveProjective.IsElliptic :=
  ⟨by rw [weierstrassCurveProjective, WeierstrassCurve.map_Δ, oneIdentity_97, map_one]; exact isUnit_one⟩

end ArithmeticAbelianHeightsCondition_70

open ArithmeticAbelianHeightsCondition_70 in
theorem hIdealGrp : ArithmeticAbelianHeightsCondition_70 := by
  intro hUp clsInProof_10 logHeightInProof_12 hIdeal hIdeal_12 smoothModel hclosedInProof_6 g
  obtain ⟨E, c, hdim, hc⟩ := hIdeal_12 logHeightInProof_12 hIdeal intermediateFieldAdjoin_16 weierstrassCurveProjective
  have hE : SmoothModelIsProperCondition_2 (⟨E.X, E.grp, E.proper, E.integral⟩ : AbelianVariety intermediateFieldAdjoin_16) :=
    hclosedInProof_6 smoothModel intermediateFieldAdjoin_16 weierstrassCurveProjective_2 E c (by rw [oneIdentity_97]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : AbelianVariety intermediateFieldAdjoin_16, B.dim = n ∧ SmoothModelIsProperCondition_2 B := by
    induction n with
    | zero => exact (clsInProof_10 intermediateFieldAdjoin_16).1
    | succ n ih =>
      obtain ⟨B, hB, hMatrixBound_2⟩ := ih
      obtain ⟨C, hC, hCm⟩ := (clsInProof_10 intermediateFieldAdjoin_16).2 B _ hMatrixBound_2 hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), hCm⟩
  obtain ⟨A, hA, isCoprimeAlgebraMap_2⟩ := key g
  refine ⟨intermediateFieldAdjoin_16, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, subringInProof_503⟩ := hUp intermediateFieldAdjoin_16 L a A isCoprimeAlgebraMap_2
  exact ⟨A', ψ, 𝒩, hψ, subringInProof_503⟩

end Arithmetic.AbelianHeights.Dual
