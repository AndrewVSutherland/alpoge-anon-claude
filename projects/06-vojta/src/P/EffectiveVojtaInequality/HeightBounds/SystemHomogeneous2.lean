module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.valuationInProof

namespace MvPolynomialCardCondition_3

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (mulLePow_3 h.1) 98 b)

private theorem sizeInProof_2 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : MatrixDerivationCondition β m H) (hmn : m ≤ n) : MatrixDerivationCondition β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem logNonneg_6 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end MvPolynomialCardCondition_3

open MvPolynomialCardCondition_3 in
theorem systemHomogeneous : LiftCondition_27 := by
  intro spanCondition_9 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 hdetImpl hvImpl shiftInProof_7
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.NumberFieldFinrankCondition_5 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    spanCondition_9 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, hdetImpl, hvImpl, shiftInProof_7⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, sizeInProof_2 hs (leAddRightLeSelfPowLe hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, atSum]
    gcongr
    · exact logNonneg_6 F
    · exact_mod_cast leAddRightLeSelfPowLe hL _

end Arithmetic.V.EffectiveForm.HeightBounds
