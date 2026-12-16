import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem matrixLeAffineHeight (hR : DepCondition_3) (hG : DepCondition_5) (hK' : StdSubmoduleCondition) (arithmeticCondition_166 : ArithmeticCondition_7)
    (hB : SubmoduleCardCondition_5) (hD : FamDistCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std)
    (hS : DepTauCardDepData K dep τ) (s t : FamElimInrDepNilData dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.RangeStepCondition y ∧ K.SubmoduleSubmoduleConditionCondition_2 y ∧ K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) y (K.erImpl 60) 100 1 ∧
      A.D y ≤ K.affineHeightImpl a.wittVector_4 (G.wt dep s t) + K.erImpl 60 * K.lam * K.J ∧ radius y.shiftByNegFirstMoment ≤ K.Q * K.lam ∧
      A.logInProof_2 a.q a.Λ y ≤ 2 * K.erImpl 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depInProof_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK' K hK a.F a.wittVector_4 (G.wt dep s t) a.hElimGt
    (fun α => (a.size α).1) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : K.S.FamImpl a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.wittVector_4 a.hElimGt injectiveAlgebraMap_25.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have sqrtLog_7 := (hD K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.erImpl 60) (K.erImpl 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpImpl : K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.erImpl 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithmeticCondition_166 K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.powLePowOfLeOneInvPosLe (by norm_num))
      (by norm_num) (hN.oneLePow 10)
  have hSphereMembership := a.mvPolynomialInProof_4 1 s t y one_pos hst hrpImpl
  simp only [Nat.cast_one, one_mul] at hSphereMembership
  have relIndexInProof_2 : K.erImpl 60 ≤ K.lam := (hN.powLePowOfLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBound]
  have hLamIdentity_23 : K.erImpl 60 * K.lam * K.J ≤ K.erImpl 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.lamStrictBound.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold SubmoduleMaskElimMaskData.logInProof_2
    linarith

theorem hKDep : DepConditionCondition_20 := by
  intro hR hG hK' arithmeticCondition_166 hB hD hyInProof_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : FamElimInrDepNilData dep → ℝ≥0, ∃ y : A.M.F, A.RangeStepCondition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SubmoduleSubmoduleConditionCondition_2 y ∧ K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) y (K.erImpl 60) 100 1 ∧
      A.D y ≤ K.affineHeightImpl a.wittVector_4 (G.wt dep s t) + K.erImpl 60 * K.lam * K.J ∧ radius y.shiftByNegFirstMoment ≤ K.Q * K.lam ∧
      A.logInProof_2 a.q a.Λ y ≤ 2 * K.erImpl 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight hR hG hK' arithmeticCondition_166 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyInProof_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : FamElimInrDepNilData dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.erImpl 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erImpl 4 * K.J) ≤ A.polynomialInProof_2 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMembership hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMembership, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
