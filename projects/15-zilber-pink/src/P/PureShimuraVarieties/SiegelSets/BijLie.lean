import P.PureShimuraVarieties.GaloisActionOnPoints.LieFderiv
import P.SiegelModularVarieties.UniformizingMaps.DifferentiableOnMemBallIffNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.MonodromyFramework.AlgImpl PureShimura.MonodromyFramework.submoduleCompletion_3 PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

lemma singleIdentity_8 {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma normBoundInProof_7 {n : ℕ} {Q : FlipCondition n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (SymplecticEmbeddingZilberPink.SmulOfPreconnectedSpaceTheory.coneImpl (X := ℝ) (V := MatrixMvPolynomialCondition n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
lemma normPos_2 (L : LieLattice n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  singleIdentity_8 (toLin'.toLinearMap ∘ₗ matrixInProof_14 L ℝ)
variable (L J) in
def matrixInProof : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.matrixInProof_17 L J)
lemma lowIdentity (x y : MatrixMvPolynomialCondition n ℝ) : matrixInProof L J x y = x ⬝ᵥ Lie.matrixInProof_17 L J *ᵥ y := toBilin'_apply' _ _ _
lemma existsMatrixTrace {b : MatrixMvPolynomialCondition n ℝ} (h : b ∈ Lie.tailGt L J) :
    Lie.polynomialInProof_2 L J b - ad L ℝ b *ᵥ Lie.polynomialInProof_2 L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.polynomialInProof_2 L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.polynomialInProof_2, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (mvPolynomialIdentity h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma matrixMapSmulEq (s : ℝ) (x y : MatrixMvPolynomialCondition n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [matrixIdentity_13, map_smul, smul_mulVec, ← matrixIdentity_13]
include hJImpl
lemma matrixIdentity_462 (x y : MatrixMvPolynomialCondition n ℝ) : matrixInProof L J x y = matrixInProof L J y x := by
  rw [lowIdentity, lowIdentity, dotProduct_mulVec, ← mulVec_transpose, show (Lie.matrixInProof_17 L J)ᵀ = Lie.matrixInProof_17 L J from hJImpl.2.1, dotProduct_comm]
lemma matrixIdentity_1184 {b : MatrixMvPolynomialCondition n ℝ} (h : b ∈ Lie.pp L J) (x y : MatrixMvPolynomialCondition n ℝ) : matrixInProof L J (ad L ℝ b *ᵥ x) y = matrixInProof L J x (ad L ℝ b *ᵥ y) := by
  rw [lowIdentity, lowIdentity, mulVec_mulVec, ← sym hJImpl h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma matrixBound_212 {b : MatrixMvPolynomialCondition n ℝ} (h : b ∈ Lie.tailGt L J) (x : MatrixMvPolynomialCondition n ℝ) : matrixInProof L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ matrixInProof L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← lowIdentity, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← matrixIdentity_1184 hJImpl h.1, sub_nonneg] at this

theorem up (valuationLePow : Bornology.IsBounded (Lie.tailGt L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.tailGt L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.tailGt L J → ε * ‖Lie.polynomialInProof_2 L J b‖ ≤ C := by
  obtain ⟨R, intermediateFieldFrame, hR⟩ := valuationLePow.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := normBoundInProof_7 hJImpl.2
  obtain ⟨A, A0Impl, hA⟩ := normPos_2 L
  obtain ⟨B, constantZeroImpl, hB⟩ := singleIdentity_8 (matrixInProof L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := existsMatrixTrace hb
  generalize Lie.polynomialInProof_2 L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have i1Impl := matrixBound_212 hJImpl h y
  have i2Impl : 0 ≤ matrixInProof L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (lowIdentity _ _).symm ▸ hJImpl.2.posSemidef.dotProduct_mulVec_nonneg _
  have i3Impl := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have i4Impl : s * ‖y‖ ^ 2 ≤ matrixInProof L J y y := (lowIdentity y y).symm ▸ hs y
  rw [← e] at i3Impl
  simp only [matrixMapSmulEq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    matrixIdentity_462 hJImpl (ad L ℝ b *ᵥ y) y] at i1Impl i2Impl i3Impl
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left i3Impl (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left i4Impl e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem totalDegreeIffEval (fr : Lie.MatrixIsHomogeneousCondition) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.tailGt L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.polynomialInProof_2 L J b‖ < c →
    (1 + ε) • b ∈ Lie.tailGt L J := by
  obtain ⟨s, s0, hs⟩ := normBoundInProof_7 hJImpl.2
  obtain ⟨A, A0Impl, hA⟩ := singleIdentity_8 ((toLin'.toLinearMap ∘ₗ matrixInProof_14 L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, constantZeroImpl, hB⟩ := singleIdentity_8 (matrixInProof L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J hJImpl _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, c3Impl⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at c3Impl
  have smImpl : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← matrixMapSmulEq, f.sum, matrixIdentity_13, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← matrixIdentity_13, matrixMapSmulEq, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← matrixIdentity_13, matrixMapSmulEq]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, c3Impl, add_comm]
  have e2 := smImpl e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.killingFormEqZero a' a d).2
    have := mulIdentity_3 (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.killingFormEqZero a' a d).1, matrixIdentity_13, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have e3Impl : matrixInProof L J e e = 2 * matrixInProof L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, matrixIdentity_1184 hJImpl cp, matrixIdentity_1184 hJImpl cp, matrixIdentity_1184 hJImpl cp, e1, e1, two_mul]
  have e4 : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have polynomialMvPolynomial : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, powIdentity_189 hJImpl cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • mulVecDotProductEq (L := L) J J
    have fromRowsEqMul : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, polynomialMvPolynomial, polynomialMvPolynomial, polynomialMvPolynomial, fromRowsEqMul, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, mulVecDotProductEq (c a), mulVec_neg, idealIffPow.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← e4, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [e4, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have i1Impl := matrixBound_212 hJImpl hb ((1 + ε) • e)
  have i2Impl := congrArg (fun x => matrixInProof L J x ((1 + ε) • e)) (existsMatrixTrace hb)
  have i3Impl := hB (Lie.polynomialInProof_2 L J b) e
  have i4Impl : s * ‖e‖ ^ 2 ≤ matrixInProof L J e e := (lowIdentity e e).symm ▸ hs e
  rw [mulVec_smul, e2] at i1Impl
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, matrixIdentity_1184 hJImpl hb.1, mulVec_smul, e2] at i2Impl
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at i1Impl i2Impl
  generalize Lie.polynomialInProof_2 L J b = y at *
  have p : 0 < matrixInProof L J e e := lt_of_lt_of_le (by positivity) i4Impl
  have t3Impl : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have powBoundInProof_12 : (1 + ε - t a) * matrixInProof L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) i3Impl (abs_nonneg _) e0.le)
  have powDivisibility : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left powDivisibility A0Impl.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D)
lemma left : ∃ F : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma submatrixEqMatrix {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem differentiableAtGtTop (differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : D.OpensDifferentiableAtToMulData f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => differentiableAtGtFderiv _ _ _ c.op.1 ((a.comp (fun v _ => (natDegreeNeEval c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, submatrixEqMatrix c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (submatrixEqMatrix c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (natDegreeNeEval F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
include hc ce
lemma subringIdentity {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : reLmCompLeft _ (c.B *ᵥ v) ∈ Lie.tailGt D.L D.y₀ ∧
    c.pt v = Lie.polynomialInProof_2 D.L D.y₀ (reLmCompLeft _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := evalIffAeval hc ce memConnectedComponentInMemMem (c.bij.1 v h).1
  rw [← submatrixEqMatrix c h, e2, Lie.xiImpl, comapIdentityEqA]
  exact ⟨hb, e1⟩
lemma vMembership_5 {v : Fin c.N → ℂ} (h : reLmCompLeft _ (c.B *ᵥ v) ∈ Lie.tailGt D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ memConnectedComponentInMemMem).2.2 _ h).1.trans (lieIdentity_3 (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact mulVecSmulMulVecSubEq D.mem _)).2)) ▸ m.1

theorem subringGtNorm : subringInProof_17 c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, intermediateFieldFrame, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (subringIdentity c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (subringIdentity c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(subringIdentity c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem idealMembership (fr : Lie.MatrixIsHomogeneousCondition) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := totalDegreeIffEval D.mem fr
  obtain ⟨r, tendstoGtAtTop, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (vMembership_5 c hc ce (by
    rw [mulVec_zero, map_zero]
    exact zeroMemLie D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := vMembership_5 c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (subringIdentity c hc ce m).1 ε e0 ?_
    rw [← (subringIdentity c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have prodEqMul : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 prodEqMul (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem subringInProof_42 (differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2) (k3 : DifferentiableOnMapsToCondition) : AutomorphicForms.MapsToAnalyticOnNhdCondition := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce differentiableAtGtFderiv D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (subringGtNorm c hc ce).filterInProof_3 k3 c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((natDegreeNeEval F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem isIntegralIdeal (fr : Lie.MatrixIsHomogeneousCondition) (differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2) : CharZeroCardCondition := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := idealMembership c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ subringInProof_17 c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, subringInProof_17.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.tendstoBound c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => natDegreeNeEval (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (subringInProof_17.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, differentiableAtGtTop c differentiableAtGtFderiv⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (differentiableAtGtTop c differentiableAtGtFderiv fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((subringInProof_17.const C).mul (((subringInProof_17.const 1).add (subringGtNorm c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory
