import P.NumberFieldHouses.EffectiveCurveHeights.FormHstrictPullback
import P.NumberFieldHouses.EffectiveCurveHeights.Factorial3

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard

private theorem mulLeAdd_3 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem subringSubfield_3 {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) :
    SubfieldWittVectorCondition a N (subringSubfield σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [subringSubfield, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [subringSubfield, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map isReducedIdeal

theorem lamMulNeZero : LamConditionRangeCondition := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, hCoeffMemExpBound, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, monicInProof_35, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero hCoeffMemExpBound monicInProof_35, ?_, fun p _ σ hu hp => ?_⟩
  · have := mulLeAdd_3 E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, subringSubfield_3 σ hD.form, (hD.data.hlam.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem lamCondition_6 : LamCondition_13 arithmeticInProof_26 :=
  lamMulNeZero _ _ formHstrictPullback factorialInProof_151

end Arithmetic.AllDegreesForm
