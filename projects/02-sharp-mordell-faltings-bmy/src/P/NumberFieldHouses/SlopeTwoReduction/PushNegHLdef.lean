import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold
import P.AbcPolynomialMethod.TowerConstants.MulLeAbcStatement

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework NumberField Module Arithmetic.AllDegreesForm Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

namespace OrderCountCondition

theorem cardEqPow_25 (r : ℕ) : Fintype.card (FrameTopSideSideData r) = 3 * (r ^ 2 + 1) := by
  simp [FrameTopSideSideData, Fintype.card_prod, Fintype.card_option]

theorem cardEqPow_22 (r : ℕ) : Fintype.card (IhCases r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [IhCases, FrameTopSideSideData, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem addIdentity_418 (t : ℕ) : cellInProof (t + 1) = 18 * (t + 2) := by
  unfold cellInProof maxCandidateOrder
  ring

theorem orderLeComputableGt (t : ℕ) :
    order t ≤ submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) := by
  have hs : 0 < arithmeticMonicCondition 3 := by norm_num [arithmeticMonicCondition, arithmeticMonicCondition_3, arithmeticMonicCondition_2, arithmeticMonicCondition_4]
  have h : 1 ≤ totalDegreeNatDegree (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) := by
    unfold totalDegreeNatDegree modularFormCard.submoduleInProof_26
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order submoduleMaxBeta_4
  exact Nat.le_mul_of_pos_right _ h

theorem countBound_5 (t : ℕ) : countImpl t ≤ transcendentalEqFinrank t := by
  have h1 := orderLeComputableGt t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ cellInProof t := by simp only [cellInProof, maxCandidateOrder]; omega
  have hq : 1 ≤ cellInProof t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) := le_trans h0 h1
  have k1Impl := Nat.mul_le_mul_left (cellInProof t ^ 2) he
  have k2Impl := Nat.mul_le_mul_right (submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t))) hq
  unfold countImpl transcendentalEqFinrank
  apply max_le <;> nlinarith

theorem cardBound_215 (t : ℕ) : Fintype.card (IhCases (cellInProof (t + 1))) ≤ countImpl (t + 1) := by
  rw [cardEqPow_22, addIdentity_418]
  unfold countImpl
  refine le_trans ?_ (le_max_left _ _)
  rw [addIdentity_418]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem cardLeCount_2 (t : ℕ) : Fintype.card (FrameTopSideSideData (cellInProof (t + 1))) ≤ countImpl (t + 1) := by
  rw [cardEqPow_25, addIdentity_418]
  unfold countImpl
  refine le_trans ?_ (le_max_left _ _)
  rw [addIdentity_418]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem cardLeCount (t : ℕ) :
    Fintype.card (FrameTopSideSideData (cellInProof (t + 1))) * (Fintype.card Unit + 1) ≤ countImpl (t + 1) := by
  rw [cardEqPow_25, Fintype.card_unit, addIdentity_418]
  unfold countImpl
  refine le_trans ?_ (le_max_left _ _)
  rw [addIdentity_418]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem matrixIdentityEqLog (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (matrixIdentity_3 (t + 1) : ℝ) * logFinrank_4 (order (t + 1)) F =
      (orderMatrixIdentity t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F) := by
  simp only [logFinrank_4, orderMatrixIdentity]
  push_cast
  ring

theorem nLeAdd_6 (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end OrderCountCondition

open OrderCountCondition in
theorem pushNegHLdef : OrderCountCondition := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hLdef : Real.log |(discr F : ℝ)| / finrank ℚ F = cfInProof F := rfl
  rw [hLdef] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := cfInProof F
  set D : ℝ := (orderMatrixIdentity t : ℝ)
  set K : ℝ := (C t (transcendentalEqFinrank (t + 1)) : ℝ)
  have hN := abcStatementNonneg x
  have hL : 0 ≤ L := valueNonneg_11 F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have hClosedBallMembership : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * AbcStatement.logarithmicRadical x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans hClosedBallMembership hX)
  have hLogarithmicRadicalEqBy : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * AbcStatement.ht x := by
    push_cast
    exact nLeAdd_6 _ _ _ hu (by nlinarith)
  have hsize : (matrixIdentity_3 (t + 1) : ℝ) * logFinrank_4 (order (t + 1)) F ≤ AbcStatement.ht x := by
    rw [matrixIdentityEqLog]
    nlinarith
  obtain ⟨c, continuousInProof_100, hLogBound_36, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize hLogarithmicRadicalEqBy
  have hθ := hC t F (IhCases (cellInProof (t + 1))) (FrameTopSideSideData (cellInProof (t + 1))) (FrameTopSideSideData (cellInProof (t + 1))) Unit (transcendentalEqFinrank (t + 1)) c
    Sum.inl (cardBound_215 t) (cardLeCount_2 t) (cardLeCount t) (countBound_5 (t + 1)) hLogBound_36 hgen
  nlinarith

end Arithmetic.Flat.One
