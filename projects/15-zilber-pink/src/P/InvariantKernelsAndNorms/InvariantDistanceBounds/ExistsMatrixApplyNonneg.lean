import P.InvariantKernelsAndNorms.RootOfUnityAverages.ApplyNonnegMapSubLeAdd
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialDegCondition
open Matrix Complex Finset PureShimura.L
open InvariantKernel (instValuationSubringMax derivLogDeriv matrixZMod ModelClosedConditionCondition PrimrecPrimrecRelCondition_2 MvPolynomialTopCondition_10)
open AutomorphicForms (kroneckerMapEqTrace)
open NormedSpace (exp)
section
variable {n : ℕ} {L : LieLattice n} {y b : MatrixMvPolynomialCondition n ℝ} {N : Seminorm ℝ (MatrixMvPolynomialCondition n ℝ)}
end
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ}
theorem existsMatrix_24 (topEquivFin : ModelClosedConditionCondition) : MvPolynomialTopCondition_10 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := topEqLam hx hy (c := 8 * n + 4) (by omega)
  have h := yMemPts hy
  obtain ⟨N, m⟩ := existsMatrix_4 h
  obtain ⟨N', m'⟩ := existsMatrix_4 (yMemPts hx)
  have e : ∀ v, instValuationSubringMax D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, instValuationSubringMax D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.aevalIdentity_5 x v).trans ?_, fun T p powerSeries => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [derivLogDeriv, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((topEquivFin D y hy).2.2.1 x hx).2.2.1, derivLogDeriv, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t powerSeries, mul_nonneg n0 powerSeries]
  · obtain ⟨b, k, rfl⟩ := xIdentity_6 hx hy
    obtain ⟨A, B⟩ := m.valuationLePow h k
    rw [lieIdentity h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), derivLogDeriv, e]
    refine (m.xiImpl h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.colIdentity v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩
theorem existsMatrixApplyNonneg : InvariantKernel.MvPolynomialTopCondition_80 := fun _ => ⟨400, by norm_num, fun D _ x hx v hvImpl => by
  have h := yMemPts hx
  obtain ⟨N, m⟩ := existsMatrix_4 h
  have e : ∀ v, derivLogDeriv D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have hValuePos_3 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := absLeOfSqLeSqPts (by rw [e] at hvImpl; push_cast at hvImpl; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := topEqLam hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ matrixInProof_17 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [idealIdentity_4, matrixEqY, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, y1Impl⟩, aevalEqZero⟩ := (existsValuationSubringAlgebraMap (matrixPosDef h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)})
    ((isClosedIdentity D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := yMemPts hy
  have y2 := H y hy y1Impl
  have hRLeY : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (detNeZero h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) = 0 := ArithmeticBoundConditionCondition.existsMonicNatDegree (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← matrixMapSmulEq]
      refine (congrArg (fun z => -(z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => aevalEqZero ⟨expMembership _ hy, o⟩) y1Impl.trans
    rwa [mul_one, mul_zero, add_zero, mulVecDotProductEq, neg_dotProduct, neg_neg, vecMulTransposeDotProductMulVecEq, neg_eq_zero, dotProduct_comm] at this)
  have maxInProof : ad D.L ℝ v *ᵥ y = 0 := by rw [mulVecDotProductEq, hRLeY, neg_zero]
  obtain ⟨N', m'⟩ := existsMatrix_4 h'
  have ofRealInv : N' (y - v) ≤ 1 / 2 := absLeOfSqLeSqPts (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.aevalIdentity_5 y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have hAddEqCastAdd : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.colIdentity (y - v) (ad D.L ℝ y *ᵥ w)
    rw [subIdentity, sub_mulVec, arithmeticEqMvPolynomial v, maxInProof, z, valueEqZero, zero_mulVec, mulVec_zero, add_zero, sub_zero, mulVecDotProductEq, map_neg_eq_map,
      (m'.pp _ (mulVecMulVecNegMulVec h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ maxInProof⟩, hAddEqCastAdd⟩
  obtain ⟨b, k, rfl⟩ := xIdentity_6 hz hy
  have t : matrixInProof_21 D.L y *ᵥ (primrecGtUnpair_2 D.L y b - y) = primrecGtUnpair_2 D.L y b - y := by
    rw [mulVec_sub, matrixEqY, matrixInProof_21, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hAddEqCastAdd _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (matrixInProof_21 D.L y *ᵥ ·) (subIdentity_50 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (matrixInProof_71 h'.1).colIdentity, t, show matrixInProof_21 D.L y *ᵥ b = -b from k.1, matrixEqY, matrixMapNegEq,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • subIdentity_50 k⟩
end PureShimura.SupportMonomialDegCondition
