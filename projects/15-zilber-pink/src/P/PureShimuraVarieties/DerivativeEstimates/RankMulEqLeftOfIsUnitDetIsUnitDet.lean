import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
open PureShimura.H
variable {D : Dt}

theorem normLeAdd {c : D.IsCompactIndLinearIndependentYData} (h : IsLocalRingIdealCondition c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : FlipCondition D.n ℚ) (B : ℝ), D.subsemiringDep D α ∧
    ∀ y ∈ c.set, ‖valuationStrictBound D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, p3Impl, primrecGtPair⟩ := h
  obtain ⟨B, hB⟩ := c.valuationLePow
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := primrecGtPair s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, p3Impl, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, p3Impl, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have k1Impl : ∀ j, matrixInProof_4 α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = isAdicCompleteIdeal (zeroLocusGt (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ zeroLocusGt (c.N j) = (s * s) • zeroLocusGt (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, matrixIdentity_8, e2]
    exact funext fun i => by simp [isAdicCompleteIdeal]
  obtain ⟨T, hT⟩ : ∃ T : MatrixMvPolynomialCondition D.n ℝ →L[ℝ] MatrixMvPolynomialCondition D.n ℝ, ∀ v, T v = matrixInProof_4 α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (matrixInProof_4 α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have k2Impl : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, k1Impl, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b k2Impl
  have e1 : valuationStrictBound D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, k2Impl, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have e3Impl : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have e4 := mul_le_mul e3Impl e2 (norm_nonneg _) ε0.le
  have e5 := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at e5
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem matrixEqArithmeticAction (γ : memPts D.n) : matrixInProof_4 (algebraMapIffMul γ) = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem arithmeticActionIdentity_13 (α : FlipCondition D.n ℚ) (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D (α * algebraMapIffMul γ) y = valuationStrictBound D α (arithmeticAction γ y) := by
  show matrixInProof_4 (α * algebraMapIffMul γ) *ᵥ y = matrixInProof_4 α *ᵥ idealIdentity ℝ γ *ᵥ y
  rw [mulIdentity_4, matrixEqArithmeticAction, mulVec_mulVec]
theorem rankMulEqLeftOfIsUnitDetIsUnitDet {q : ℕ} {α : FlipCondition D.n ℚ} (h : SubalgebraEndFilterRelData D q α) {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ) : SubalgebraEndFilterRelData D q (α * algebraMapIffMul γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (idealIdentityIdentity (R := ℚ) γ).1)).trans h.1.1, rfl,
    MvPolynomialIsHomogeneousCondition.mul h.1.2.2.1 (idealIdentityIdentity_3 g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show valuationStrictBound D (α * algebraMapIffMul γ) y ∈ D.X
    rw [arithmeticActionIdentity_13]
    exact h.1.2.2.2 _ (MonodromyFramework.AlgImpl.arithmeticActionMembership g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (algebraMapIffMul γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end PureShimura.Z.submonoidCondition
