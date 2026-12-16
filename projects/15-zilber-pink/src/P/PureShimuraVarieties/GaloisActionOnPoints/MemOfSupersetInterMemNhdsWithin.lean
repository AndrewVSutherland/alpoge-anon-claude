import P.PureShimuraVarieties.GaloisActionOnPoints.ContractibleSpaceContractibleSpace
import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory
open Matrix Filter Topology PureShimura.L NormedSpace
theorem tailGtClosureMono (e : IsAlgebraicSubDepCondition) : ContractibleSpaceIsPreconnected := tailGt fun D y m =>
  closure_mono (Set.image_mono fun _ m => (Exists.choose_spec m).2.1) (((e D).1 y m).2.2 _)
theorem idealMembership_2 {n : ℕ} {Q T : FlipCondition n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (v : MatrixMvPolynomialCondition n ℝ) :
    (T *ᵥ v) ⬝ᵥ Q *ᵥ T *ᵥ v ≤ (T * T).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨P, P', d, e, rfl, rfl⟩ := mulEqDiagonal_3 h s
  have e' := mul_eq_one_comm.1 e
  have k : ∀ w, w ⬝ᵥ (P'ᵀ * P') *ᵥ w = (P' *ᵥ w) ⬝ᵥ P' *ᵥ w := fun w => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [k, k, mulVec_mulVec, ← mul_assoc, ← mul_assoc, e', one_mul, ← mulVec_mulVec, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, e', one_mul, mul_assoc _ P', e', mul_one, diagonal_mul_diagonal, trace_diagonal,
    dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => d i * d i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)) (mul_self_nonneg _)
theorem memOfSupersetInterMemNhdsWithin (cn : AutomorphicForms.BasisAevalIdentityCondition) : SubmoduleContractibleSpaceCondition := fun D c h ρ => by
  have h0 := yMemPts h
  refine ⟨fun x m => ⟨m.1, mem_of_superset (inter_mem_nhdsWithin _ (((continuousInProof_42 c).tendsto x).eventually_lt_const
    ((initForallFinSuccMem h).1 m).2)) fun _ i => (initForallFinSuccMem h).2 i⟩, fun l => ⟨(initForallFinSuccMem h).2 ⟨h, (nIdentity_16 h0).trans_lt l⟩, contractibleSpaceInProof h l⟩,
    fun g r => ?_,
    fun ρ' l => ⟨_, isCompactBound_3 h ρ, fun _ m => ⟨m.1, ((initForallFinSuccMem h).1 m).2.le⟩, fun _ m => (initForallFinSuccMem h).2 ⟨m.1, m.2.trans_lt l⟩⟩,
    fun y hy => by rw [initForallFinSuccMem h, initForallFinSuccMem hy, traceMulCommMulVecSmulEq, and_iff_right h, and_iff_right hy], ?_⟩
  · have u := mul_nonsing_inv _ r.1.1
    have k : ∀ w, addSubmonoidOneBound D.L (g *ᵥ c) (g *ᵥ w) = addSubmonoidOneBound D.L c w := fun w => by
      rw [addSubmonoidOneBound, MvPolynomialIsHomogeneousCondition.matrixInProof_21 r.1.2 u, MvPolynomialIsHomogeneousCondition.matrixInProof_21 r.1.2 u, mul_assoc, ← mul_assoc g⁻¹, ← mul_assoc g⁻¹, mul_eq_one_comm.1 u,
        one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, addSubmonoidOneBound]
    refine Set.ext fun y => ⟨?_, fun m => ?_⟩
    · rintro ⟨w, m, rfl⟩
      exact (initForallFinSuccMem (r.2 c h)).2 ⟨r.2 w m.1, k w ▸ ((initForallFinSuccMem h).1 m).2⟩
    · have e : g *ᵥ g⁻¹ *ᵥ y = y := by rw [mulVec_mulVec, u, one_mulVec]
      exact ⟨_, (initForallFinSuccMem h).2 ⟨((cn D).2.1 g r).1.2 y m.1, by rw [← k, e]; exact ((initForallFinSuccMem (r.2 c h)).1 m).2⟩, e⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : MatrixMvPolynomialCondition D.n ℝ) 1).image
    (continuous_const.mul ((N.AddMonoidHomLeftExpContinuousTheory.continuousInProof_2 D).pow 2)).matrix_trace (f := fun y => (matrixInProof_21 D.L c * ad D.L ℝ y ^ 2).trace)).bddAbove
  obtain ⟨a, a0, ha⟩ := N.AddMonoidHomLeftExpContinuousTheory.summableGtExp D {c} (Set.singleton_subset_iff.2 h) isCompact_singleton
  obtain ⟨C, c1, c2, c3Impl⟩ : ∃ C, |(matrixInProof_21 D.L c).trace| + 2 * B < C ∧ c ⬝ᵥ matrixInProof_17 D.L c *ᵥ c / a ≤ C ∧ 1 ≤ C :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨C, fun y hy => ⟨(initForallFinSuccMem h).2 ⟨hy, ?_⟩, fun t m => ?_⟩⟩
  · have s1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have s0 := zero_lt_one.trans_le s1
    have := hB ⟨(1 + ‖y‖)⁻¹ • y, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0]
      linarith), rfl⟩
    beta_reduce at this
    rw [matrixMapSmulEq, smul_pow, mul_smul_comm, trace_smul, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (pow_pos s0 2)] at this
    rw [addSubmonoidOneBound, show matrixInProof_21 D.L y = 1 + (2 : ℝ) • ad D.L ℝ y ^ 2 from rfl, mul_add, mul_one, mul_smul_comm, trace_add, trace_smul,
      smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right c1 (pow_pos s0 2), le_abs_self (matrixInProof_21 D.L c).trace,
      le_mul_of_one_le_right (abs_nonneg (matrixInProof_21 D.L c).trace) (one_le_pow₀ (n := 2) s1)]
  obtain ⟨Y, p, rfl⟩ := mNePolynomial h hy
  have l1 := ((initForallFinSuccMem h).1 m).2
  have l2Impl := ((le_add_of_nonneg_right ((matrixPosDef h0).posSemidef.dotProduct_mulVec_nonneg Y)).trans (low h0 p)).trans l1.le
  have expLeNorm : a * ‖oneLeFinrank D.L c Y‖ ^ 2 ≤ addSubmonoidOneBound D.L c (oneLeFinrank D.L c Y) * c ⬝ᵥ matrixInProof_17 D.L c *ᵥ c := by
    obtain ⟨d⟩ := mulEqOneCommMatrix (matrixPosDef h0) (p.sym h0)
    refine (ha c rfl _).trans ((idealMembership_2 (matrixPosDef h0) (by rw [(expIdentity_7 d).1, d.sym]) c).trans_eq (congrArg (· * _) ?_))
    rw [traceMulCommMulVecSmulEq, addSubmonoidOneBound, oneLeFinrank, (p.ex h0).1.matrixInProof_21 (expEqOne_4 _), mul_assoc (exp _), ← (p.ex h0).2.1, ← mul_assoc, mul_assoc,
      matrixEqOne_6 h0.1, mul_one]
  have t0 := (Nat.cast_nonneg _).trans l2Impl
  have C0 := zero_le_one.trans c3Impl
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg C0 t0)).2 fun i => (norm_le_pi_norm _ i).trans
    (abs_le_of_sq_le_sq' (le_trans (le_of_mul_le_mul_left (expLeNorm.trans ?_) a0) (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le c3Impl ((Nat.one_le_cast.2 i.pos).trans l2Impl)) two_ne_zero)) (mul_nonneg C0 t0)).2
  exact (mul_le_mul l1.le ((div_le_iff₀' a0).1 c2) ((matrixPosDef h0).posSemidef.dotProduct_mulVec_nonneg c) t0).trans_eq (by ring)
end PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory
