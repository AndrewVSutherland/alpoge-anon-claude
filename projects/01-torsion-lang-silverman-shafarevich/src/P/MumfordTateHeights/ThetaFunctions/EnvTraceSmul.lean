import P.MumfordTateHeights.ThetaFunctions.TraceEnv

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixIff {N : ℤ} {x y : Matrix ι ι ℤ} : CoreCondition N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem matrixIffMulAssoc {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : CoreCondition N (v * x) (y * v)) (h' : CoreCondition N (u * y) (z * u)) :
    CoreCondition N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := matrixIff.1 h
  obtain ⟨m', h'⟩ := matrixIff.1 h'
  refine matrixIff.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem traceEqZ_2 {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * isAlgebraicIff a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * isAlgebraicIff a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [isAlgebraicIff]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [addIdentity_75, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [matrixMapNegEq_2, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem singleIdentity_49 (i j : ι) : isAlgebraicIff (single i j 1) = single i j 1 := by
  ext a b
  simp [isAlgebraicIff, single]

theorem matrixInProof_242 {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : MvPolynomialIsHomogeneousCondition_2 (U : Set (Matrix ι ι ℚ)) q) (intermediateFieldFrame : 0 < R)
    (H : ∀ x, isAlgebraicIff x ∈ U → (∀ y, isAlgebraicIff y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    MvPolynomialIsHomogeneousCondition_2 (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨intermediateFieldFrame, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← mulIdentity_7, ← mulIdentity_7, traceIdentity_6, traceIdentity_6, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : isAlgebraicIff (of m) = ((R : ℚ) / q) • isAlgebraicIff B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [isAlgebraicIff, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • isAlgebraicIff A = ((R : ℚ) / q) • (q : ℚ) • isAlgebraicIff A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem matrixInProof_192 {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (prodEqMul : ∀ x ∈ C, pr x = x)
    (modelInProof : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : MatrixDerivationCondition (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← prodEqMul x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (modelInProof i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem e5 (c0 : addSubgroupToAffine) (z1Impl : SubmoduleMatrixCondition_2) (z2Impl : DerivationMvPowerSeriesCondition) (lamIdentity : LieSubalgebraMatrixCondition) (e2 : AlgebraicNumbersCondition) (e3Impl : E3) (e4 : SubPairwiseCondition) : FullCondition := by
  intro ι _ _
  obtain ⟨a1, z1Impl⟩ := z1Impl ι
  obtain ⟨a2, z2Impl⟩ := z2Impl ι
  obtain ⟨c, lamIdentity⟩ := lamIdentity ι
  obtain ⟨a3, e3Impl⟩ := e3Impl ι
  obtain ⟨a4Impl, e4⟩ := e4 ι
  refine ⟨(a3 + a4Impl + 2) * a2 + (c.factorial + (a3 + (a3 + a4Impl + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE xNeZeroIsHomogeneousXNotMem hJImpl pf mt totalDegreeIffEval G
  obtain ⟨C, env⟩ := e2 ι E J T.mNePolynomial
  obtain ⟨pr, e, e0, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3⟩ := e4 E J X C T.mNePolynomial hE xNeZeroIsHomogeneousXNotMem hJImpl env
  have q0 := totalDegreeIffEval.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    MatrixCoreConditionCondition_3 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ MatrixMatrixCondition_7 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := e3Impl E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE xNeZeroIsHomogeneousXNotMem hJImpl env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N inlInr_2 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, isUnitComap, u1, primrecGtUnpair⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.mNePolynomial.aevalIdentity isUnitComap).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N inlInr_2).1 _ p isUnitComap, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (hvImpl | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 hvImpl
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => matrixIffMulAssoc (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := primrecGtUnpair y hy
        exact ⟨z, hz, matrixIffMulAssoc h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear e3Impl e4 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • isAlgebraicIff l))ᵀ * isAlgebraicIff E * isAlgebraicIff a).trace = z := fun l r aevalIff_2 hl => traceEqZ_2 fun a ha => by
    have tendstoGtAtTop : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aevalIff_2 q0).ne'
    have hAevalIffIdentity_3 : (r : ℤ) ∣ q := by exact_mod_cast aevalIff_2
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (isAlgebraicIff a) = isAlgebraicIff b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := modelInProof_3 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((hAevalIffIdentity_3.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := sizeInProof m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, matrixMapInjectiveEq, matrixMapInjectiveEq, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact hAevalIffIdentity_3.mul_right _
    refine ⟨z, ?_⟩
    rw [maxLeMaxRightMap, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (isAlgebraicIff l)ᵀ = isAlgebraicIff lᵀ from rfl,
      ← mulIdentity_7, ← mulIdentity_7, traceIdentity_6, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (isAlgebraicIff x * pr (isAlgebraicIff y)).trace = r * z := fun x r aevalIff_2 hx y => by
    have tendstoGtAtTop : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aevalIff_2 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r aevalIff_2 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [maxLeMaxRightMap, prodEqMul _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (isAlgebraicIff (-(x * E))ᵀ)ᵀ = isAlgebraicIff (-(x * E))ᵀᵀ from rfl, ← mulIdentity_7, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hValuePos_3 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have pXImpl : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 pXImpl hδ ⊢
  have intermediateFieldSubmatrix := matrixInProof_192 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + a4Impl)) δ0 m1 prodEqMul (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((modelInProof i j a b).trans (pow_le_pow_left₀ (by linarith) pXImpl _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [singleIdentity_49, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have pYImpl : ∀ n, (p ^ (a3 + a4Impl) + 2) ^ n ≤ p ^ ((a3 + a4Impl + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + a4Impl) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, modularFormDiscriminant_2, hN⟩ := (z1Impl _ _ (by positivity) intermediateFieldSubmatrix).2 env.nd
  have inlInr_2 := modularFormDiscriminant_2.1
  refine ⟨(z2Impl _ (by positivity)).1 _ _ ((pYImpl a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, matrixInProof_242 (U := 𝔫.toSubmodule) totalDegreeIffEval (by positivity)
      (lamIdentity 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r aevalIff_2 x hx h i j => ?_), ?_⟩
  · rw [env.cenImpl]
    exact ((z2Impl _ (by positivity)).2.2 _ ⊥ intermediateFieldSubmatrix fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := modularFormDiscriminant_2.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r aevalIff_2 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, singleIdentity_49, trace_single_mul, sub_eq_zero] at this
    rw [prodEqMul _ hB, trace_mul_comm, ← this] at hz
    simp only [isAlgebraicIff, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nLePow p2 _) (mul_le_mul hδ (hN.trans (pYImpl a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end ThetaFunctions
