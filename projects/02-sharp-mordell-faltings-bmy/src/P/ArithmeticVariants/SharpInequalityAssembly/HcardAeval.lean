module
public import P.ArithmeticVariants.SharpInequalityAssembly.VariantsConditionCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.AevalDistinct

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.PrimeCharPCondition
open MvPolynomial Arithmetic.V.EffectiveForm

namespace MatrixRelativeInequalityAtCondition

theorem powBoundInProof_1648 {a : ℕ} {G G' : ℕ → ℕ} (hS : Arithmetic.V.GrowthSteps.MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have hcastInProof : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold Arithmetic.V.GrowthSteps.arithmeticInProof
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have hidImpl : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le hcastInProof n
  have frameInProof_17 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (hidImpl 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have hfaImpl : (g + 2) ^ 4 ≤ Arithmetic.V.GrowthSteps.arithmeticInProof a g := by
    unfold Arithmetic.V.GrowthSteps.arithmeticInProof
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (hfaImpl.trans ((hS.1.2 g).trans (frameInProof_17.trans (hS.2 g))))

end MatrixRelativeInequalityAtCondition

open MatrixRelativeInequalityAtCondition LiftCardConditionCondition_3 in
theorem hcardAeval_2 : MatrixRelativeInequalityAtCondition := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (matrixDependent ρ).det ≠ 0 := by rw [aevalEqMatrix_2]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := powBoundInProof_1648 hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have hCardEqBy_2 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, boundedDegree hCardEqBy_2 (boundedDegreeCard_17 hρ s l),
    boundedDegree hCardEqBy_2 (boundedDegreeCard_18 hρ), hD, aevalIdentity_290 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((aevalIdentity_290 hT' s l).trans (aevalIdentity_290 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, boundedDegreeMvPolynomial_3 _, boundedDegreeMvPolynomial_2 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDet_3]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, boundedDegree ?_ (boundedDegreeCard _ fun s t => boundedDegreeCard_17 hρ s (I t)),
    boundedDegree ?_ (boundedDegreeMembership_3 Finset.univ _ fun t _ => boundedDegree_3 (boundedDegreeCard_18 hρ) (boundedDegreeMvPolynomial (I t))),
    ?_, aevalIdentity_345 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end Arithmetic.Variants.Toolkit.PrimeCharPCondition
