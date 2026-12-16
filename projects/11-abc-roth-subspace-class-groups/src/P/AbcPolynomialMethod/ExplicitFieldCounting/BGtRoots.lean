import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData
import P.AbcPolynomialMethod.ExplicitFieldCounting.MvPolynomial2
import P.AbcPolynomialMethod.ExplicitFieldCounting.MatrixEqFinitePlace

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open Fintype (card)

namespace ExplicitBoundsCountingFieldsBounds_7

theorem countingFieldsBoundsLePow (h : ℕ) :
    ∀ k : ℕ, 16 * (CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := countingFieldsBoundsLePow h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem countingFieldsBoundsLeAdd {d g : ℕ} (hd : d ≤ g) :
    CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[d] (2 * g + 1) ≤ explicitBoundsCountingFieldsBounds_2 (2 * g + 1) := by
  have h₁ := countingFieldsBoundsLePow (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold explicitBoundsCountingFieldsBounds_2
  calc CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[d] (2 * g + 1) ≤
        16 * (CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end ExplicitBoundsCountingFieldsBounds_7

theorem bGtRoots : ExplicitBoundsCountingFieldsBounds_7 := by
  intro bGt roots g d σ _ x hd hx
  have hH : Bounded (2 * g + 1) (CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.mvPolynomialInProof_60 x) :=
    CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.boundedDegree bGt
        (by omega) (CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.boundedDegreeCard_16 bGt x hx)
  obtain ⟨R, hR, hvalImpl⟩ := CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.mvPolynomialBoundedDegree_4 bGt roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.mvPolynomialInProof_60 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcoImpl, -⟩ :=
      bGt σ (Fin d) (CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[d] (2 * g + 1)) 0 0 0
    exact CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.boundedDegree bGt (ExplicitBoundsCountingFieldsBounds_7.countingFieldsBoundsLeAdd
        (by omega))
        (hcoImpl R hR α)
  · have hy : (Sum.elim X (C ∘ matrixInProof_74 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        matrixInProof_74 (C ∘ z) := by
      rw [CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.matrixIdentity_722]; rfl
    have h := hvalImpl (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ matrixInProof_74 z)) hy
    rw [CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.mvPolynomialEqAeval_28] at h
    simp only [CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2.mvPolynomialEqAeval_10] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds.CountingFieldsBounds.TowerConstants
