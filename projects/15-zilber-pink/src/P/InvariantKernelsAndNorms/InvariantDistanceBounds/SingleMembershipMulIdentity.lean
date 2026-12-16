import P.InvariantKernelsAndNorms.InvariantDistanceBounds.QuotientGroupThreePos
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int AlgebraicIndependentIntermediate IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2 BsImpl RankMatrixCondition idealEqLog SecNilIsNilpotentSecData submoduleResidueField subgroupRingAut idealMvPolynomial_8 PolynomialEvalCondition aevalIff_2 matrixInProof_6 DenMatrixCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelModularVarieties.IntegralClosureBounds
open SiegelModularVarieties (ex)
variable {D : Dt} {M k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}

theorem powIdentity_449 {g g' J : ℝ} (p : 0 ≤ J) (e : g' * J ^ 2 = g) : √(g ^ k) = J ^ k * √(g' ^ k) := by
  rw [← e, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
theorem arithmeticActionIdentity_17 (cn : BasisAevalIdentityCondition) (h : D.subringInProof_4 M k f) {γ} (i : γ ∈ D.subMembership M) (m : y ∈ D.X) : idealEqLog D k f (arithmeticAction γ y) = idealEqLog D k f y := by
  rw [W.idealEqLog, W.idealEqLog, h.2 γ i y m, powIdentity_449 (norm_nonneg _) (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) m).2.2, norm_mul, norm_pow, mul_left_comm, mul_assoc]; rfl
theorem mulLeMulOfNonnegRightCastLe_3 {Z Z' : ℕ} (h : SecNilIsNilpotentSecData D Z y) (l : Z ≤ Z') : SecNilIsNilpotentSecData D Z' y := ⟨h.1, fun a n => (h.2 a n).trans
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) ((TorCondition.posDefInProof h.1).posSemidef.dotProduct_mulVec_nonneg _))⟩
theorem normLeC_12 (ch : N.EqvSymCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (h : D.subringInProof_4 3 k f) (u : LinearIndependentEvalCondition D k f) (a : D.IsCompactIndLinearIndependentYData) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, hValuePos_3, O, -, o', -, H⟩ := matrixInProof_30 D 3 a a.K three_pos a.existsValuationSubringAlgebraMap.1 a.existsValuationSubringAlgebraMap.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.existsValuationSubringAlgebraMap.1.image_of_continuousOn (((ch D).1 _ mvPolynomialEqSum).1.mono a.existsValuationSubringAlgebraMap.2))
  have constantCoeffEqAdd := Set.prod_mono (IntermediateFieldAdjoinCondition.intermediateFieldGt (m := a.m) three_pos hValuePos_3) o'
  obtain ⟨C, hC⟩ := cS.exists_bound_of_continuousOn (a1.continuousOn.mono constantCoeffEqAdd)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS (f := Θ) fun p hp =>
    let ⟨K, t, ht, l⟩ := (a1 p (constantCoeffEqAdd hp)).contDiffAt.exists_lipschitzOnWith
    ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨C₂, p₂, g2⟩ := castGtLeC (D := D) cn
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (a.N j i : ℂ)‖ := ⟨_, rfl⟩
  have A0Impl : 0 ≤ A := hA ▸ by positivity
  refine ⟨(|C| + K) * (C₂ * (1 + A) ^ (D.n * 2)) ^ k * ((D.n * 2 * k).factorial * Real.exp 1), fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.subringExt fun j => I * t j‖ ≤ ‖t‖ * A := by
    rw [hA, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
  have n2Impl := (g2 _ x (a.existsValuationSubringAlgebraMap.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.subringExt fun j => I * t j‖ ≤ (1 + A) * (1 + ‖t‖) by nlinarith [norm_nonneg t]) _) p₂)
  have e := a2 x (a.existsValuationSubringAlgebraMap.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 hValuePos_3).trans_le (z j)) tr
  have m := IntermediateFieldAdjoinCondition.qParamIff three_pos z
  have q1Impl : ∀ j, ‖(fun j => ex (I * t j / (2 * (3 : ℕ)))) j‖ ≤ Real.exp (-t j) := fun j => by
    rw [show (fun j => ex (I * t j / (2 * (3 : ℕ)))) j = exp (-(Real.pi * t j / 3) : ℝ) from congrArg exp (by
      push_cast; linear_combination Real.pi * t j / 3 * I_mul_I), norm_exp_ofReal]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)])
  generalize (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q at e m q1Impl
  have n1 : ‖Θ (q, D.co D.y₀ x)‖ ≤ (|C| + K) * Real.exp (-‖t‖) := by
    rcases isEmpty_or_nonempty (Fin a.m) with _ | _
    · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
      exact (hC _ ⟨m, x, hx, rfl⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right K.2))
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
      ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (valuationEqOne_6 (‖·‖ ≤ 1)
        (fun i => (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 m)) (by simp) j)), x, hx, rfl⟩
    have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simp [Function.update_of_ne n]]
    have := hK.dist_le_mul (q, D.co D.y₀ x) ⟨m, x, hx, rfl⟩ _ m'
    rw [a3 u _ (constantCoeffEqAdd m') ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
    exact this.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg C)) (d.trans ((q1Impl j).trans (Real.exp_le_exp.2 (neg_le_neg
      ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (hj i)))))) dist_nonneg (by positivity))
  have toNNRealSubmodule := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + ‖t‖) (by positivity)
    (D.n * 2 * k))) (Real.exp_pos (-‖t‖)).le
  rw [mul_assoc (_ : ℝ), ← Real.exp_add, add_neg_cancel_right] at toNNRealSubmodule
  rw [← e, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) n2Impl k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left toNNRealSubmodule (by positivity)))
  generalize 1 + A = u, 1 + ‖t‖ = v, |C| + K = w
  ring
theorem bddAboveInProof_2 (ch : N.EqvSymCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (comapIffValuation : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (h : D.subringInProof_4 3 k f) (u : LinearIndependentEvalCondition D k f) :
    BddAbove (idealEqLog D k f '' D.X) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨𝒞, f1, f2, -⟩ := comapIffValuation D 3 three_pos dvd_rfl
  choose C hC using normLeC_12 ch cn matrixInProof_30 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C', Set.forall_mem_image.2 fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← arithmeticActionIdentity_17 cn h i m]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (norm_nonneg _)
    (c0 _ (arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) m)).2.1))).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))

theorem mvPolynomialAevalEquiv (W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) (h : ∀ x ∈ W, x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, ad D.L ℝ v *ᵥ x ∈ W) : W = ⊥ := by
  let S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) := ⨅ x ∈ W, W.comap (ad D.L ℝ x).mulVecLin
  have ms : ∀ v, v ∈ S ↔ ∀ x ∈ W, ad D.L ℝ v *ᵥ x ∈ W := fun v => by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq v, neg_mem_iff]
  have u : IsUnit (isKillingDistinct D.L ℝ).det := (detNeZero D.mem).isUnit
  have y0Impl := (ms _).1 ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S D.y₀).1 fun φ q => by
    obtain ⟨z, hz⟩ : ∃ z, ∀ v, φ v = z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v := ⟨(fun i => φ (Pi.single i 1)) ᵥ* (isKillingDistinct D.L ℝ)⁻¹, fun v => by
      rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ u, vecMul_one]
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)⟩
    have sk : ∀ a b c, a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ad D.L ℝ b *ᵥ c = -((ad D.L ℝ b *ᵥ a) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ c) := fun a b c => by
      rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right (addEqZero b), neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    have subIsSymm : ∀ a b, a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ b = b ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ a := fun a b => by rw [traceIdentity, traceIdentity, trace_mul_comm]
    have e : isKillingDistinct D.L ℝ * (ad D.L ℝ D.y₀ * ad D.L ℝ z * ad D.L ℝ D.y₀) = 0 := mvPolynomialIdentity_4 fun a b => by
      have := (Submodule.mem_dualAnnihilator φ).1 q _ ((ms (ad D.L ℝ (ad D.L ℝ D.y₀ *ᵥ b) *ᵥ ad D.L ℝ D.y₀ *ᵥ a)).2 fun x m => by
        rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        exact sub_mem ((h _ ((h x m).2 _ ⟨a, rfl⟩)).2 _ ⟨b, rfl⟩) ((h _ ((h x m).2 _ ⟨b, rfl⟩)).2 _ ⟨a, rfl⟩))
      rw [hz, sk, neg_eq_zero, subIsSymm] at this
      simp only [← mulVec_mulVec, zero_mulVec, dotProduct_zero]
      rw [sk, mulVecDotProductEq z, mulVec_neg, dotProduct_neg, this, neg_neg]
    rw [((isUnit_iff_isUnit_det _).2 u).mul_right_eq_zero] at e
    rw [hz, traceIdentity, ← neg_eq_zero, ← trace_neg, ← mul_neg, ← D.mem.1, pow_succ, ← mul_assoc, trace_mul_comm, pow_two, ← mul_assoc,
      ← mul_assoc, e, zero_mul, trace_zero])
  refine eq_bot_iff.2 fun x m => by_contra fun n => ((TorCondition.posDefInProof (mvPolynomialEqSum (D := D))).dotProduct_mulVec_pos n).ne' ?_
  have m' : L.matrixInProof_21 D.L D.y₀ *ᵥ x ∈ W := by
    rw [L.matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem m (W.smul_mem _ (y0Impl _ (y0Impl x m)))
  have := (h _ (add_mem m m')).1
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, (h _ m).1, (h _ m').1, traceIdentity, trace_mul_comm, ← traceIdentity] at this
  rw [star_trivial, TorCondition.traceIdentity_2]
  linarith
theorem subIdentity_39 (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (singleMembership : SubmoduleMatrixAlgebraicCondition_2) (nd : PolynomialEvalCondition) {D₀ : Dt} (s₀ : IsStarProjectionCondition D₀) (n : ℕ) : ∃ c : ℕ, ∀ (D : Dt) ι (X Z k : ℕ) f, IsStarProjectionCondition D →
    D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < k → f ∈ D.castGtDet → (∀ y ∈ D.X, idealEqLog D k f y ≤ 1) → ∀ x, SecNilIsNilpotentSecData D Z x →
      ∃ y, SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D k f y := by
  suffices H : ∀ m, ∃ c : ℕ, ∀ (D : Dt) ι (X Z k : ℕ) f, IsStarProjectionCondition D → D.n = m → PrimeMatrixCondition D₀ D ι X X → 0 < k → f ∈ D.castGtDet →
      (∀ y ∈ D.X, idealEqLog D k f y ≤ 1) → ∀ x, SecNilIsNilpotentSecData D Z x →
        ∃ y, SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D k f y by
    choose c hc using H
    obtain ⟨e, he⟩ := Finite.exists_le fun m : Fin (n + 1) => c m
    refine ⟨e, fun D ι X Z k f a b d p q r x t => (hc _ D ι X Z k f a rfl d p q r x t).imp fun y o => ?_⟩
    have l : c D.n ≤ e := he ⟨_, Nat.lt_succ_of_le b⟩
    exact ⟨mulLeMulOfNonnegRightCastLe_3 o.1 (Nat.pow_le_pow_right (by omega) l), o.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_cast; omega) (Nat.mul_le_mul_right _ l)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))⟩
  intro m
  by_cases q : ∃ (D₁ : Dt) (ι₁ : _) (X₁ : ℕ), IsStarProjectionCondition D₁ ∧ D₁.n = m ∧ PrimeMatrixCondition D₀ D₁ ι₁ X₁ X₁
  swap
  · exact ⟨0, fun D ι X _ _ _ a b d => (q ⟨D, ι, X, a, b, d⟩).elim⟩
  obtain ⟨D₁, ι₁, X₁, s₁, rfl, b₁⟩ := q
  have fx : subgroupRingAut D₁ 1 = D₁.X := Set.ext fun y => and_iff_left (one_mulVec y)
  obtain ⟨c, hc⟩ := nd D₁ 1 1 ⟨⟨by simp, by simp⟩, by simp⟩ (mul_one _) (one_mulVec _) (fun W h => mvPolynomialAevalEquiv W fun x m =>
    ⟨(h x m).2.1, fun v p => (h x m).2.2 v p (one_mulVec v)⟩) (fun z => s₁.1 (by rw [← one_mulVec D₁.y₀, z, zero_mulVec]))
    (mul_one _) (by simp)
  refine ⟨c, fun D ι X Z k f a b d p o r x t => ?_⟩
  obtain ⟨g, relIndexNeZero, -⟩ := singleMembership D₀ D₁ ι₁ D ι _ _ _ _ s₀ s₁ a b₁ d b.symm
  obtain ⟨t1, -, -, t2, j, j1Impl, -, j2Impl, -⟩ := tr D₁ D g relIndexNeZero
  obtain ⟨_, _, c0, -⟩ := (cn D₁).2.2.2.2
  have j0Impl : ∀ y ∈ D₁.X, j y ≠ 0 := fun y m z => (c0 y m).1.ne' (by rw [← (j2Impl y m).1, z]; simp)
  have e : ∀ y ∈ D₁.X, idealEqLog D₁ k (fun y => f (g *ᵥ y) / j y ^ k) y = idealEqLog D k f (g *ᵥ y) := fun y m => by
    rw [W.idealEqLog, W.idealEqLog, powIdentity_449 (norm_nonneg _) ((mul_comm _ _).trans (j2Impl y m).1), norm_div, norm_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (j0Impl y m)))]
  obtain ⟨x, m, rfl⟩ := t1.surjOn t.1
  rw [fx] at hc
  obtain ⟨y, m', q1Impl, q2Impl⟩ := hc D g X Z k _ a relIndexNeZero (fun ω q => Submodule.subset_span ⟨1, by simp [TrdegOverCondition_2], ext_iff_mulVec.2 fun v => by
    obtain ⟨v, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (relIndexNeZero.1.trans (relIndexNeZero.2.1.trans (Module.finrank_fin_fun ℝ).symm))).ge (Submodule.mem_top (x := v))
    rw [matrixInProof_6, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec, mulVecLin_apply, mulVec_mulVec, q, Matrix.mul_one]⟩)
    d.2.2.2.2.1 p (powGt ((t2 f).1 o.1) j1Impl.1 j0Impl k) (fun y m => (e y m).trans_le (r _ (t1.mapsTo m))) x m t
  exact ⟨_, q1Impl, e x m ▸ e y m' ▸ q2Impl⟩

theorem normLePow (ackBound_3 : SiegelModularVarieties.CardBallCondition) (n : ℕ) : ∃ C : ℕ, ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := by
  choose C hC using fun e => ackBound_3 e (ball 0 1) (closedBall 0 (1 / 2)) (fun x => max (1 / 2) (2 * ‖x‖)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball one_half_lt_one) (by fun_prop) fun _ _ => lt_max_of_lt_left one_half_pos
  obtain ⟨c, hc⟩ := Finite.exists_le fun e : Fin (n + 1) => C e
  refine ⟨c, fun e l m => (hC e m).imp fun E ⟨a, b, h⟩ => ⟨a, b.trans (Nat.mul_le_mul_right _ (hc ⟨e, Nat.lt_succ_of_le l⟩)),
    fun f s d z q x p => ?_⟩⟩
  have s0 := (norm_nonneg _).trans (q 0 (mem_ball_self one_pos))
  have : ∀ j : ℕ, (∀ x ∈ ball 0 1, ‖f x‖ ≤ s * 2 ^ j * max (1 / 2) (2 * ‖x‖) ^ m) →
      ‖f x‖ ≤ s * 2 ^ 0 * max (1 / 2) (2 * ‖x‖) ^ m := fun j => by
    induction j with
    | zero => exact fun h => h x (mem_ball_zero_iff.2 (by linarith))
    | succ j ih => exact fun r => ih fun y o => (le_total ‖y‖ (1 / 2)).elim (fun l => (h f _ d z r y
        (mem_closedBall_zero_iff.2 l)).trans_eq (by ring)) fun l => (q y o).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_right s0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (le_max_of_le_right (by linarith)))))
  have := this m fun y o => (q y o).trans (by
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right s0 (one_le_pow₀ (by linarith [le_max_left (1 / 2) (2 * ‖y‖)])))
  rwa [pow_zero, mul_one, max_eq_left (by linarith)] at this
theorem powBoundInProof_11 (N l : ℕ) : l ^ N ≤ (N + 1) ^ N * 2 ^ l :=
  (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ l N.succ_pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) N).trans (by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ N.le_succ).trans (Nat.div_mul_le_self _ _))))
theorem matrixZModIdentity_61 (cn : BasisAevalIdentityCondition) (normLeR : ModelClosedConditionCondition) (m : x ∈ D.X) (m' : y ∈ D.X) : idealEqLog D k f x = ‖comapIffValuation D k f y x‖ * √(matrixZMod D x y ^ k) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have a := (c0 y m').1
  have b := norm_pos_iff.2 ((normLeR D y m').2.2.1 x m).2.1
  have := powIdentity_449 (k := k) b.le (div_mul_cancel₀ (cardEqT D x * cardEqT D y) (pow_pos b 2).ne')
  rw [mul_pow, Real.sqrt_mul' _ (by positivity)] at this
  rw [W.idealEqLog, comapIffValuation, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, mul_assoc, matrixZMod,
    ← this, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
theorem detLog (cn : BasisAevalIdentityCondition) (normLeR : ModelClosedConditionCondition) {c c' m : ℕ} (nu : ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
    1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c) {β χ} (h : HasDerivAtCondition c' D 1 y (d := existsFderivContDiff D) β χ) (o : f ∈ D.castGtDet) (b : ∀ x ∈ D.X, idealEqLog D k f x ≤ 1)
    (g : ∀ s : ℝ, DifferentiableOn ℂ (fun a => comapIffValuation D k f y (χ a)) (ball 0 1) → (∀ a ∈ ball 0 1, ‖comapIffValuation D k f y (χ a)‖ ≤ s) →
      ∀ a, ‖a‖ ≤ 1 / 4 → ‖comapIffValuation D k f y (χ a)‖ ≤ s * (1 / 2) ^ m) (hx : x ∈ D.X) (q : c' * derivLogDeriv D x y ≤ 1 / 16) :
    idealEqLog D k f x ≤ (2 ^ c) ^ k * (1 / 2) ^ m := by
  have z := mem_ball_self (x := (0 : Fin (existsFderivContDiff D) → ℂ)) one_pos
  have hy : y ∈ D.X := h.gEqInl.1 ▸ (h.pt 0 z).1.1
  have d0 : ∀ x, 0 ≤ derivLogDeriv D y x := fun x => (TorCondition.posDefInProof hy).posSemidef.dotProduct_mulVec_nonneg _
  have r1 : ∀ x ∈ D.X, matrixZMod D x y ^ k ≤ 1 := fun x m => pow_le_one₀ (nu x m y hy).1.le ((le_mul_of_one_le_right (nu x m y hy).1.le
    (le_add_of_nonneg_right (div_nonneg (d0 x) c.cast_nonneg))).trans (nu x m y hy).2.1)
  obtain ⟨a, ha, rfl⟩ := h.gEqInl.2 x ⟨hx, one_mulVec x⟩ (by rw [((normLeR D y hy).2.2.1 x hx).2.2.1]; linarith)
  have n := ((h.pt a ha).2.2 0 z).1
  rw [sub_zero, h.gEqInl.1] at n
  obtain ⟨φ, p1, p2⟩ := ((normLeR D y hy).1 _).1 ((subalgebraInProof_6 D).mul_mem o ((subalgebraInProof_6 D).pow_mem (castGtMembership cn (kroneckerMapEqTrace D y)) k)).1
  rw [matrixZModIdentity_61 cn normLeR hx hy]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (r1 _ hx))).trans (g _ (((p1.comp β.differentiableOn fun a m =>
    ⟨_, (h.pt a m).1.1, (h.pt a m).2.1⟩).mul_const _).congr fun a m => (div_eq_mul_inv _ _).trans (congrArg (· * _)
      ((p2 _ (h.pt a m).1.1).trans (congrArg φ (h.pt a m).2.1)))) (fun a m => ?_) a (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2)
  have m' := (h.pt a m).1.1
  have d1 := ((h.pt 0 z).2.2 a m).2
  rw [h.gEqInl.1, zero_sub, norm_neg] at d1
  have e := (matrixZModIdentity_61 cn normLeR m' hy).symm.trans_le (b _ m')
  have tendstoGtAtTop := (nu _ m' y hy).1
  have r2 := one_le_pow₀ ((nu _ m' y hy).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (d0 _))
    (show _ ≤ (2 : ℝ) by nlinarith [mem_ball_zero_iff.1 m, norm_nonneg a]) c) tendstoGtAtTop.le)) (n := k)
  refine (le_mul_of_one_le_right (norm_nonneg _) r2).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (pow_le_of_le_one (by positivity) (r1 _ m') two_ne_zero)) (norm_nonneg _)).trans e)
theorem subringStrictBound (cn : BasisAevalIdentityCondition) (h : D.subringInProof_4 3 k f) (b : BddAbove (idealEqLog D k f '' D.X)) (m : x ∈ D.X) (n : f x ≠ 0) : ∃ a : ℂ,
    D.subringInProof_4 3 k (a • f) ∧ (∀ y ∈ D.X, idealEqLog D k (a • f) y ≤ 1) ∧ ∃ y ∈ D.X, 1 / 2 < idealEqLog D k (a • f) y := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have l := fun y m => le_csSup b ⟨y, m, rfl⟩
  have p := (mul_pos (norm_pos_iff.2 n) (Real.sqrt_pos.2 (pow_pos (c0 x m).1 k))).trans_le (l x m)
  obtain ⟨_, ⟨y, q, rfl⟩, r⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x, m⟩) (half_lt_self p)
  generalize sSup (idealEqLog D k f '' D.X) = S at l p r
  have e : ∀ y, idealEqLog D k ((S : ℂ)⁻¹ • f) y = idealEqLog D k f y / S := fun y => by
    rw [W.idealEqLog, W.idealEqLog, Pi.smul_apply, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg p.le, mul_assoc, div_eq_inv_mul]
  exact ⟨(S : ℂ)⁻¹, ⟨(subalgebraInProof_6 D).smul_mem h.1 _, fun γ i y m => by simp only [Pi.smul_apply, smul_eq_mul, h.2 γ i y m]; ring⟩,
    fun y m => (e y).trans_le ((div_le_one p).2 (l y m)), y, q, ((lt_div_iff₀ p).2 (by linarith)).trans_eq (e y).symm⟩
theorem powBoundInProof_689 {A : ℝ} {a b c K : ℕ} (p : 0 ≤ A) (h : A ≤ 2 ^ a) (q : 0 < K) :
    A ^ (c * K) * ((2 ^ b) ^ K * (1 / 2) ^ ((a * c + b + 1) * K)) ≤ 1 / 2 := by
  have : A ^ c * (2 ^ b * (1 / 2) ^ (a * c + b + 1)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h c)
    (by positivity)).trans_eq (by rw [← pow_mul, ← mul_assoc, ← pow_add, pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact (pow_le_of_le_one (by positivity) (this.trans one_half_lt_one.le) q.ne').trans this
theorem powBoundInProof_460 {j S c m e n l k V : ℕ} (a : e ≤ n) (b : j ≤ S * (m + 1) ^ e) (d : m + 1 ≤ c * l * (k + 1)) (h : 2 ^ l ≤ V * (k + 1)) :
    j ^ 2 ≤ S ^ 2 * (c * (2 * n + 1)) ^ (2 * n) * V * (k + 1) ^ (2 * e + 1) :=
  calc j ^ 2 ≤ (S * ((c * l) ^ n * (k + 1) ^ e)) ^ 2 := Nat.pow_le_pow_left (b.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left d e).trans
        ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => by simp [z] at d) a)))))) 2
    _ = S ^ 2 * c ^ (2 * n) * (k + 1) ^ (2 * e) * l ^ (2 * n) := by generalize k + 1 = u; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ((powBoundInProof_11 _ _).trans (Nat.mul_le_mul_left _ h))).trans_eq (by
      generalize k + 1 = u, 2 * n + 1 = v; ring)

theorem singleMembershipMulIdentity (ch : N.EqvSymCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (valuationLePow : ComputableUniformlyCondition) (co : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (ackBound_3 : SiegelModularVarieties.CardBallCondition) : ConeConditionSubringCondition := by
  intro tr normLeR _ nu hl singleMembership polynomialMvPolynomial supportEqUpdate nd mulIdentity_5 addBound_2 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := subIdentity_39 cn tr singleMembership nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := polynomialMvPolynomial n
  obtain ⟨diagonalInProof_6, hHlift_8⟩ := supportEqUpdate n
  obtain ⟨c₆, hHlift_7⟩ := mulIdentity_5 n
  obtain ⟨hComputableGt_3, hAddBound_55⟩ := addBound_2 n
  obtain ⟨hMapOfNatIdentity, hAckBound_10⟩ := normLePow ackBound_3 n
  obtain ⟨hLevelLamEqMulNonneg, hOneHalfLtOne⟩ : PbImpl fun W => W + (W + 3) ^ diagonalInProof_6 := by pb
  obtain ⟨e, he⟩ : PbImpl fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ hComputableGt_3 * hMapOfNatIdentity) ^ 2 * ((hLevelLamEqMulNonneg * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := by pb
  refine ⟨e, fun D ι X k j f siImpl hn toAffinePoint a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := toAffinePoint.2.2.2.2.1
  have i1Impl : D.subsemiringDep D 1 := (show algebraMapIffMul (1 : memPts D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (D.subMembership 3).one_mem)
  have totalDegreeIffEval : ∀ B, 0 < B → DenMatrixCondition B (1 : FlipCondition D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : MatrixZModCondition D (D.subMembership 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn siImpl dt 1 1 _ i1Impl (totalDegreeIffEval 1 one_pos) (aIdentity_5.ge mvPolynomialEqSum)
  beta_reduce
  obtain ⟨u₀, u1, primrecGtUnpair, wittVector⟩ := hHlift_7 D X hn siImpl dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have k1Impl : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 primrecGtUnpair wittVector k1Impl ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := wittVector y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 k1Impl) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have hNLeT_2 := valuationLePow D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ cardEqT D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (primrecGtUnpair y m) 2⟩
  obtain ⟨s, s1, s2⟩ := hAddBound_55 D X hn siImpl dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, HasDerivAtCondition c₃ D 1 p (d := existsFderivContDiff D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have w1Impl := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have w2Impl := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at w1Impl w2Impl
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, e3Impl⟩ := hAckBound_10 _ en (((l + 1) * hLevelLamEqMulNonneg * c₁ + c₂ + 1) * (k + k₀))
  refine powBoundInProof_460 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ hComputableGt_3) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (hLevelLamEqMulNonneg * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.subringInProof_4 3 k fun x => ∑ i, u i * f i x := arithmeticActionIff.1 (sumMembership_13 (fun i => subringIdentitySubMembership le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (vanishingIdealEqIdeal addBound_3 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, f3Impl⟩ := subringStrictBound cn (subringGtMul g u1) (bddAboveInProof_2 ch cn matrixInProof_30 co (subringGtMul g u1) (IntermediateFieldAdjoinCondition.matrixIsCompactSingleton matrixInProof_30 three_pos g hNLeT_2)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 f3Impl v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F siImpl hn toAffinePoint K0 f1.1 f2 x (by_contra fun oneLtValuation => (f3Impl.trans_le (hHlift_8 D X hn siImpl dt _ 1 1 1 _ 1 F l1 i1Impl
    (mul_one _) (totalDegreeIffEval 1 one_pos) K0 (subringIdentitySubMembership le_rfl f1) (fun y m => f2 y m.1) x (aIdentity_5.ge m) oneLtValuation)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y i1Impl (totalDegreeIffEval _ (by omega)) (aIdentity_5.ge t.1).2 (mulLeMulOfNonnegRightCastLe_3 t (Nat.le_add_right _ _))
  have := detLog cn normLeR (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => e3Impl _ r d
    fun a o => by rw [comapIffValuation, v0 p hp a o, zero_mul, zero_div]) (arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [arithmeticActionIdentity_17 cn f1 i t.1] at this
  refine (f3Impl.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (powBoundInProof_689 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((hOneHalfLtOne (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left w1Impl.le _))

end PureShimura.InvariantKernel.J
