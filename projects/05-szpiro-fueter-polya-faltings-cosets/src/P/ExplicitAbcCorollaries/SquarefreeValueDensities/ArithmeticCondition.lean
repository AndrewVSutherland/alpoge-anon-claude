module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.FilterPos
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CorollariesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

def ArithmeticCondition_252 : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 q (1 / ((t : ℝ) + 1)) A

theorem arithmeticInProof_241 (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3)
    (hE : ArithmeticRangeCoeffCondition) (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (h : ArithmeticCondition_252) : ArithmeticCondition_260 := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, leftNeZeroOfMulKey hH hS hC hE hT hR hQ (by omega) hF⟩

theorem arithmeticNonneg_6 (h : ArithmeticCondition_252) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem castRingHomSeparable (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3)
    (hE : ArithmeticRangeCoeffCondition) (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (extInProof_4 : CastRingHomSeparableCondition_16)
    (h3 : CastRingHomSeparableCondition_18) (hW : IccCardCondition) (hM : CastRingHomSeparableCondition_17) (squarefreeInProof_10 : CastRingHomSeparableCondition_42) (hSqImpl : SquarefreePrimeConditionCondition)
    (hK : CastRingHomSeparableCondition_32) (h : ArithmeticCondition_252) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          Corollaries.AlgebraMapCondition_6.rangeFilter_22 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have hcountImpl : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = powerFreeCount f 2 X := by
    intro X
    unfold powerFreeCount
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => hSqImpl _
  rw [← squarefreeInProof_10 f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [hcountImpl, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := arithmeticNonneg_6 h f.natDegree hr
    obtain ⟨C, hC'⟩ := mulLeNatDegree hH hS hC hE hT hR hQ extInProof_4 h3 hW hM hsep hr le_rfl hF
    exact ⟨powerSavingExponent f.natDegree A / 2, by unfold powerSavingExponent; positivity, C, fun X _ => by rw [hcountImpl]; exact hC' X⟩

theorem isCoprimeDvdEval (hH : MatrixZModIsHomogeneousCondition) (hS : NatDegreeCastRingHomCondition_2) (hC : LogMaxCondition_3)
    (hE : ArithmeticRangeCoeffCondition) (hT : MvPolynomialIsCoprimeCondition) (hR : IsCoprimeAbcStatementCondition) (hQ : ArithmeticLogDiscrCondition) (extInProof_4 : CastRingHomSeparableCondition_16)
    (h3 : CastRingHomSeparableCondition_18) (hW : IccCardCondition) (hP : CastRingHomSeparableCondition_19) (hK : CastRingHomSeparableCondition_45) (hL : PrimeIsCoprimeCondition_5)
    (h : ArithmeticCondition_252) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := arithmeticNonneg_6 h f.natDegree hr
    exact primeSquarefree hH hS hC hE hT hR hQ extInProof_4 h3 hW hP hsep hr (hL f hloc) hF

end Arithmetic.PolynomialAbcCorollaries
