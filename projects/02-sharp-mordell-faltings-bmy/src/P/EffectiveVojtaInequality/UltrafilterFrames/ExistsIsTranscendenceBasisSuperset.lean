module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open DerivationCharZeroTheory

private lemma sumIteEqSubEqZero (ext : CharZeroIntermediateFieldCondition_3) : CharZeroIntermediateFieldCondition_6 := by
  intro K _ _ κ s T D hT hD E hE
  have h := ext K κ K (Fin s) T hT (E - ∑ j, E (T j) • D j)
    (fun x hx => by simp [hE x hx, hD.1 _ x hx])
    (fun i => by simp [hD.2, Finset.sum_ite_eq'])
  exact sub_eq_zero.mp h

private lemma infinitePlaceToAlgebra (ext : CharZeroIntermediateFieldCondition_3) : CharZeroInfinitePlaceCondition := by
  intro K₀ K _ _ _ _ j infinitePlaceInProof κ s T₀ D₀ D hT hj hFactorialIdentity hD a x
  let _ : Algebra K₀ K := j.toAlgebra
  let d : Derivation ℚ K₀ K :=
    (D a).compAlgebraMap K₀ - (Algebra.linearMap K₀ K).compDer (D₀ a)
  have hd : ∀ y, d y = D a (j y) - j (D₀ a y) := fun y => rfl
  have h := ext K₀ infinitePlaceInProof K (Fin s) T₀ hT d
    (fun y hy => by rw [hd, hD.1 a _ (hj y hy), hFactorialIdentity.1 a y hy, map_zero, sub_zero])
    (fun i => by
      have h1 := hD.2 a i
      simp only [Function.comp_apply] at h1
      rw [hd, h1, hFactorialIdentity.2 a i]
      split_ifs <;> simp)
  have hx := congrArg (fun e : Derivation ℚ K₀ K => e x) h
  simp only [hd, Derivation.zero_apply] at hx
  exact (sub_eq_zero.mp hx).symm

theorem existsIsTranscendenceBasisSuperset : DualConditionCondition_2 := fun ext => ⟨sumIteEqSubEqZero ext, infinitePlaceToAlgebra ext⟩

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
