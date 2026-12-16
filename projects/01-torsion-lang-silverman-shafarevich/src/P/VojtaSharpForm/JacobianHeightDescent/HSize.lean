module
public import P.VojtaSharpForm.JacobianHeightDescent.System

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroMvPolynomialCondition_8)
open Fintype (card)

namespace LiftCondition

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem sizePos (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem sizeInProof_2 {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : MatrixDerivationCondition X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : MatrixDerivationCondition Y (size L') P :=
  ⟨hP.1.trans (sizeBound_2 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (sizeBound_2 hL)))⟩

theorem powBoundInProof_675 {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end LiftCondition

open LiftCondition in
theorem subInProof_40 : LiftCondition := by
  intro wittVector_117 argumentInProof_3 hInProof_5 s τ _ _ a X L ℓ m J p ω U hsa hMulLeMulOfNonnegLeftIdentity_21 hInProof_6 hm hX hAevalIdentity_6 hns
  simp only [MvPolynomialArithmeticCondition_2, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, hH0, hHInProof_2, hHInProof_4⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', hValuePos_6, hdegImpl, hcoeff, hHcoeff⟩ := wittVector_117 (Fin s) U p H hH0 hsub
    refine Or.inl fun hno => hno H' hValuePos_6 ⟨hdegImpl.trans hHInProof_2.1, fun b => ?_⟩ hHcoeff
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact hHInProof_2.2 e
  · obtain ⟨ρ, hρ, het⟩ := hAevalIdentity_6
    obtain ⟨j, hj, H'', hdegImpl, hnorm, hEmptyGtFinrank⟩ := argumentInProof_3 (Fin s) τ p U ρ ω H het hsub hHInProof_4
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, hEmptyGtFinrank⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := hInProof_5 (Fin s ⊕ U) a ℓ m X J H hcard hMulLeMulOfNonnegLeftIdentity_21 hm hX hHInProof_2
      refine ⟨hdegImpl.trans (hHInProof_2.1.trans (sizeBound_2 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (powBoundInProof_675 hHInProof_2.1 (sizePos ℓ))
    · rw [Function.update_of_ne hij]
      exact sizeInProof_2 (hρ i) hXY hY hInProof_6

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
