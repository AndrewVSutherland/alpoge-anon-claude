import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.Size

set_option autoImplicit false
namespace UniformPoints.AdjoinXAddOneMulTheory.C
open UniformPoints.C UniformBounds

theorem uniformPoints_56 (integralIdentity : UniformPoints.C.ValuationSubringContainsSpecial) (chartAtEqFderiv : UniformPoints.C.SubmoduleFiniteDimensionalCondition) (one : UniformPoints.C.SubringPullCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.C.MonotoneCardConditionCondition := by
  rintro n b finsuppAntidiagIffDegree b0Impl ih k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity _ μ l' fkImpl aMemIntermediateField rfl valueNeZero_2 singleMembership lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have boundedDegreeRename_2 : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact b0Impl
    | succ d => rw [s1, s1]; exact finsuppAntidiagIffDegree d.le_succ
  have hValuePos_27 : ∀ d, 0 < β d := fun d => (s0.ge.trans (boundedDegreeRename_2 d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (hofEqTop hValuePos_27) fun factorialBound => ?_, lw⟩
  obtain ⟨ptsImage, tb, intermediateFieldInProof_7⟩ := coneImpl fg isHomogeneousIdentity.tb (aMemIntermediateField trivial)
  obtain ⟨E, submoduleZMod, -⟩ := (vEqZero k (RatFunc K) ptsImage (Option σ) _ tb).1
  obtain ⟨v1, J, J0Impl, g1, lo⟩ := integralIdentity k K (RatFunc K) σ z D RatFunc.X E isHomogeneousIdentity RatFunc.adjoin_X submoduleZMod μ l singleMembership lw
  have finrankEqSubmodule : ∀ c j, submoduleInProof_184 D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ submoduleInProof_184 D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have mvPowerSeriesConstantCoeff_5 : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := hValuePos_27 d; positivity)
  refine countImpl hValuePos_27 J0Impl lo (chartAtEqFderiv k (RatFunc K) ptsImage intermediateFieldInProof_7 (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (submoduleInProof_184 D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (mvPowerSeriesConstantCoeff_5 d))
    (fun d d' q => inv_anti₀ (mvPowerSeriesConstantCoeff_5 d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (boundedDegreeRename_2 q)))))) fun F d j N equivFinInProof tr lt j0Impl powBoundCastInjective => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos J0Impl _)).not_ge this
  rw [inv_mul_le_iff₀' (mvPowerSeriesConstantCoeff_5 d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | inlInr_2
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0Impl.ne'
  obtain ⟨ι, i1Impl, i2Impl, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, a4Impl⟩, ackBound_2⟩ := powBoundCastInjective
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E isHomogeneousIdentity RatFunc.adjoin_X submoduleZMod μ l F fkImpl (aMemIntermediateField trivial) valueNeZero_2 singleMembership lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N equivFinInProof tr
    (Nat.le_of_lt_succ lt) (hValuePos_27 d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos j0Impl (mul_pos (mul_pos two_pos lw.1) J0Impl))
    ((Nat.lt_mul_div_succ _ inlInr_2).le.trans_eq (mul_comm _ _)) ⟨ι, i1Impl, i2Impl, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (finrankEqSubmodule _ j), a4Impl⟩, ackBound_2⟩
  exact matrixIdentity_3 ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (boundedDegreeRename_2 (Nat.le_of_lt_succ lt)))).trans_lt factorialBound) ((least m q).trans le)

end UniformPoints.AdjoinXAddOneMulTheory.C
