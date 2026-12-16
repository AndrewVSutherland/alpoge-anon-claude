import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.SiegelSets.EqvBij
import P.PureShimuraVarieties.DerivativeEstimates.NormLeMul
import P.PureShimuraVarieties.SiegelSets.BijLie

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura PureShimura.Dt K K.P Filter Matrix

theorem normNonneg_4 (D : Dt) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : MatrixMvPolynomialCondition D.n ℝ, ∀ i j, |D.summableGtExp y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.normPos_2 D.L
  set f := LinearMap.toContinuousLinearMap (isKillingDistinct D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : MatrixMvPolynomialCondition D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have vAddRingChar : D.summableGtExp y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have submoduleInProof_37 : ∀ v, f v = isKillingDistinct D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [submoduleInProof_37, Dt.summableGtExp, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : MatrixMvPolynomialCondition D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.summableGtExp y i j = (D.summableGtExp y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.summableGtExp y i j| = ‖(D.summableGtExp y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.summableGtExp y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [vAddRingChar, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have q1Impl : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have q2Impl : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left q2Impl (norm_nonneg f)).trans (le_of_eq (by ring))

theorem addIdentity_1268 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem forAllDataContainsSpecialLinear_2 {F : ℕ → ℕ} (g : submoduleCompletion F) : MatrixIsHomogeneousCondition_2 (casesZero F) := by
  intro D R b h l
  have := SubringEqvCondition.sAImpl ForAllDataInProof.intermediateFieldSubalgebraGt h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  have B : ContainsSpecialLinearImpl (A 200 R) := (sAImpl h.1).factorialBoundIdentity 200
  have submoduleSubfield_3 : A 1 (A 200 R) ≤ b := (addIdentity_1268 200).trans_le ((powBoundInProof_22 g R (j := 201) (i := 0) (k := 99)).trans (powBoundInProof_31 g l))
  have d : elimCard (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.summableGtExp y *ᵥ x)) ∧
      (∀ i j, |D.summableGtExp y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.IsUnitCondition D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : MatrixMvPolynomialCondition D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ comapIdentity x‖ := mvPolynomialValuationSubring (sAImpl h.1) 200
  obtain ⟨K1, -, h1⟩ := PureShimura.MonodromyBounds.PbImpl.low D
  obtain ⟨K2, -, h2⟩ := normNonneg_4 D
  obtain ⟨subgroupInProof_7, -, h3⟩ := PureShimura.MonodromyBounds.PbImpl.existsNeZeroInjective D
  obtain ⟨NormedAddCommGroupNormedSpace_6, -, h5⟩ := PureShimura.Z.submonoidCondition.normLeComapIdentity (D := D)
  refine asIdealIdentity_2 B d ?_ submoduleSubfield_3
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop subgroupInProof_7, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop NormedAddCommGroupNormedSpace_6] with u u1 primrecGtUnpair wittVector u4 hNLeT_2
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (PureShimura.MonodromyBounds.PbImpl.valueNonneg_12 hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right wittVector (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right hNLeT_2 (norm_nonneg _))

end PureShimuraBounds.SiegelSetBounds
