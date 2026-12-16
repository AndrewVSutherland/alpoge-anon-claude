import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.Const
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace CanonicalHeights.P.NegOneSqIsOfFinOrderIffPowEqOneTheory
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem intermediateFieldGt (hk : YPairCondition) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem mvPolynomialIffEval (hk : YPairCondition) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (ackMembership (G i)) ≤ B) : ht (ackMembership fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (ackMembership fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (intermediateFieldGt hk (x := optionEquivLeftEqZero 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [ackMembership, optionEquivLeftEqZero])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (intermediateFieldGt hk (x := ackMembership (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [ackMembership, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [ackMembership, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end CanonicalHeights.P.NegOneSqIsOfFinOrderIffPowEqOneTheory

theorem CanonicalHeights.P.toFunInvFun_2 (idealInProof_2 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (lin : CanonicalHeights.CardCondition_2) (matrixInProof_125 : CanonicalHeights.MvPolynomialCardCondition_18) : CanonicalHeights.RowMatrixCondition :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => CanonicalHeights.P.NegOneSqIsOfFinOrderIffPowEqOneTheory.sMemEval idealInProof_2 hk lin matrixInProof_125 (fun _ _ _ _ G _ => CanonicalHeights.P.NegOneSqIsOfFinOrderIffPowEqOneTheory.mvPolynomialIffEval hk G) m
