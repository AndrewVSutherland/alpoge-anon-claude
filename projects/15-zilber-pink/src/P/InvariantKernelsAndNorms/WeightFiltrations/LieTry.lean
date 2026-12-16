import P.InvariantKernelsAndNorms.WeightFiltrations.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open AutomorphicForms.P (normLeC connectedComponentInEqCastGtEq cardEqLinearMap valuePos_30 mvPolynomialEqSum detIdentity_9 ringHomEqSupport E ofApplyEqRange renameEqCoeff)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x x' y v : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}

theorem mulIdentity_797 (M : FlipCondition D.n ℂ) : isKillingDistinct D.L ℂ * ringHomEqSupport D M = Mᴴ * isKillingDistinct D.L ℂ := mul_nonsing_inv_cancel_left _ _ AutomorphicForms.P.isUnitDet_3
theorem lieEqProd {b : MatrixMvPolynomialCondition D.n ℝ} (h : b ∈ Lie.tailGt D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → MatrixMvPolynomialCondition D.n ℝ} (f : Lie.subringInProof_4 D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : cardEqT D (Lie.polynomialInProof_2 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := AutomorphicForms.P.fieldIdentity (D := D)
  have e := lieInProof_13 _ D.L _ D.mem b h s t c f B hB
  have a := detIdentity_9 hB (ringHomEqSupport D (Lie.expBound_7 D.L (Lie.xiImpl D.L D.y₀ b)) * Lie.expBound_7 D.L (Lie.xiImpl D.L D.y₀ b))
  rw [Matrix.mul_assoc (ringHomEqSupport _ _), ← Matrix.mul_assoc _ (ringHomEqSupport _ _), Matrix.mul_assoc _ _ (ringHomEqSupport _ _), mulIdentity_797,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [ofApplyEqRange, E, ((lieInProof_6 D _ mvPolynomialEqSum).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem detEqTrace {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : matrixInProof_12 (e a) * matrixInProof_12 (e a) = matrixInProof_12 (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (matrixInProof_12 (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.finrankEqA_2 i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← detEqRank i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem matrixNegMulVecEq (hy : y ∈ D.X) (p : v ∈ D.pp y) : instValuationSubringMax D y v = v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v := by
  rw [instValuationSubringMax, show D.summableGtExp y = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (iffMulVecLinApplyMulVecNeg (yMemPts hy)).1 p, mulVec_neg, neg_neg]
theorem hdetImpl {κ : Type} [Fintype κ] [DecidableEq κ] {A : MatrixMvPolynomialCondition D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.OpensDifferentiableAtToMulData fun x => A x i j) :
    D.OpensDifferentiableAtToMulData fun x => (A x).det := by
  simp only [det_apply']
  exact mvPolynomialInProof_2.sumIdentity_5 (R := mvPolynomialInProof_2.differentiableAtGtTop D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (mvPolynomialInProof_2.prodDistinct fun i _ => a _ _)
theorem castGt_2 (M : FlipCondition D.n ℂ) : D.OpensDifferentiableAtToMulData (D.castGt M) :=
  (mvPolynomialInProof_2.differentiableMulVecLin (mvPolynomialInProof_2.existsIdealSpan lieInProof_3 lieInProof_6) (mvPolynomialInProof_2.subringInProof_26 lieInProof_3 lieInProof_6 (mvPolynomialInProof_2.existsIdealSpan lieInProof_3 lieInProof_6)) D).1 M
theorem mvPolynomialIdentity_8 (hy : y ∈ D.X) : 0 < cardEqT D y := valuePos_30 continuousContinuous comapIdentityConnectedComponentIn hy

variable (h : submonoidEnd_2 D l r τ B q)
include h
theorem normLeSingle (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : matrixInProof_6 l *ᵥ v = v) (p : v ∈ D.pp y) :
    continuousLinearMapProj_2 r v * ofRealIdentity (τ y) = -(ofRealIdentity (τ y) * continuousLinearMapProj_2 r v) ∧ continuousLinearMapProj_2 r (ad D.L ℝ y *ᵥ v) = ofRealIdentity (τ y) * continuousLinearMapProj_2 r v := by
  have e1 := mvPolynomialIdentity_40 h hy b
  have e2 := mvPolynomialIdentity_40 h hy (closedConditionIdentity_3 h hy.2 b)
  have j := ((coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)).1
  rw [mulVecLinApplyMulVecMulVecEq hy.1 p, map_neg] at e2
  generalize ofRealIdentity (τ y) = J, continuousLinearMapProj_2 r v = A, continuousLinearMapProj_2 r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem castGtEqGrpOver (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ 2 = cardEqT D y * cardEqT D x ∧
    ‖(τ x - grpOver (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, evalIdentity⟩ := existsMatrixTrace hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (matrixInProof_6 l).mulVecLin LinearMap.id) := fun u a v b => closedConditionIdentity_3 h a b
  have fb : matrixInProof_6 l *ᵥ b = b := (((lieInProof_3 _ D.L y (yMemPts hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, traceEqZero⟩ := lieInProof_9 _ D.L y (yMemPts hy.1) b m.1
  replace traceEqZero : ∀ a, matrixInProof_6 l *ᵥ c a = c a := traceEqZero _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (lieInProof_6 D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have mvPolynomialInProof : ∀ a, 0 ≤ c a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ c a := fun a =>
    matrixNegMulVecEq hy.1 (pc a) ▸ (matrixPosDef (yMemPts hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have grImpl := (congrArg (cardEqT (normLeC hy.1)) e).symm.trans (lieEqProd (D := normLeC hy.1) m f t1)
  have g0Impl := mvPolynomialIdentity_8 (D := normLeC hy.1) ((connectedComponentInEqCastGtEq hy.1).ge hx.1)
  refine ⟨_, g0Impl, grImpl.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (mvPolynomialInProof a)), cardEqLinearMap continuousContinuous comapIdentityConnectedComponentIn hy.1 hx.1, ?_⟩
  have j := ((coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)).1
  have lie : ∀ u v, matrixInProof_6 l *ᵥ u = u → matrixInProof_6 l *ᵥ v = v → continuousLinearMapProj_2 r (ad D.L ℝ u *ᵥ v) = continuousLinearMapProj_2 r u * continuousLinearMapProj_2 r v - continuousLinearMapProj_2 r v * continuousLinearMapProj_2 r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have analyticAtGtPolynomial := fun a => (normLeSingle h hy (traceEqZero a) (pc a)).1
  have r1 : ∀ a, continuousLinearMapProj_2 r (ad D.L ℝ (c a) *ᵥ y) = continuousLinearMapProj_2 r (c a) * ofRealIdentity (τ y) := fun a => by
    rw [mulVecDotProductEq, map_neg, (normLeSingle h hy (traceEqZero a) (pc a)).2, analyticAtGtPolynomial]
  have oneMemPow : ∀ a a', a ≠ a' → continuousLinearMapProj_2 r (c a) * continuousLinearMapProj_2 r (c a') = 0 := fun a a' d => by
    have k1Impl := lie _ _ (traceEqZero a) (traceEqZero a')
    have k2Impl := lie _ _ (traceEqZero a) (closedConditionIdentity_3 h (traceEqZero a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.killingFormEqZero a a' d).1, map_zero] at k1Impl
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.killingFormEqZero a a' d).2, map_zero, r1] at k2Impl
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (k2Impl * ofRealIdentity (τ y) - continuousLinearMapProj_2 r (c a') * analyticAtGtPolynomial a * ofRealIdentity (τ y) + k1Impl * ofRealIdentity (τ y) * ofRealIdentity (τ y)) +
      continuousLinearMapProj_2 r (c a) * continuousLinearMapProj_2 r (c a') * j
  have powBoundInProof : ∀ a, (4 : ℝ) • continuousLinearMapProj_2 r (c a) ^ 3 = continuousLinearMapProj_2 r (c a) := fun a => by
    have k := congrArg (continuousLinearMapProj_2 r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (traceEqZero a) (closedConditionIdentity_3 h (traceEqZero a) (closedConditionIdentity_3 h (traceEqZero a) hy.2)),
      lie _ _ (traceEqZero a) (closedConditionIdentity_3 h (traceEqZero a) hy.2), r1] at k
    have := analyticAtGtPolynomial a
    generalize ofRealIdentity (τ y) = J, continuousLinearMapProj_2 r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := normLeSingle h hy fb ((lieInProof_6 D y hy.1).2.1.le m.1)
  have matrixInProof_35 : (1 + (2 : ℝ) • continuousLinearMapProj_2 r b).det ^ 2 = (cardEqT (normLeC hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (ofRealIdentity (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • continuousLinearMapProj_2 r b).det = (1 - (2 : ℝ) • continuousLinearMapProj_2 r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : continuousLinearMapProj_2 r b * continuousLinearMapProj_2 r b = ∑ a, t a ^ 2 • continuousLinearMapProj_2 r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [oneMemPow _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast g0Impl.le, grImpl, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • continuousLinearMapProj_2 r b) * (1 + (2 : ℝ) • continuousLinearMapProj_2 r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • continuousLinearMapProj_2 r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), detEqTrace _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (powBoundInProof a * continuousLinearMapProj_2 r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (continuousLinearMapProj_2 r (c a) * oneMemPow a a' d * continuousLinearMapProj_2 r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← castInProof_3, (h.totalDegreeEqTrace y hy _ (traceEqZero a)).1 (pc a), matrixNegMulVecEq hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, w1Impl, w2Impl⟩ := matrixEqExp h hx hy
  have y0Impl := (mvPolynomialPolynomial_3 h hy).2.det_pos
  have x0 := (mvPolynomialPolynomial_3 h hx).2.det_pos
  have v := integralIdentity (M := 1 + (2 : ℝ) • continuousLinearMapProj_2 r b) (Eq.trans (by
    rw [evalIdentity, Lie.xiImpl, map_add (zMod_7 r), map_smul, ← matrixEqZMod_3, ← matrixEqZMod_3, Lie.colIdentity, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, matrixIdentity_706,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (mulEqDiagonal_2 (mvPolynomialPolynomial_3 h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) w1Impl)
  have n := congrArg (fun M => ‖det M‖) w2Impl
  simp only [det_mul, norm_mul, grpOverEqDet, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg y0Impl.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) y0Impl) (by positivity) two_ne_zero).1 matrixInProof_35,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ y0Impl.ne' ?_
  linear_combination ‖(τ x - grpOver (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - grpOver (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem hkerImpl (k : ModelClosedConditionCondition) (σ : Pt g) : ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), (τ x - σ).det = f x := by
  choose f a b using differentiableAtGtTop h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, hdetImpl fun i j => sub_mem (S := Subring _) (H := mvPolynomialInProof_2.differentiableAtGtTop D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem maxNumInProof (k : ModelClosedConditionCondition) : AnalyticOnNhdSymCondition := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (subgroupRingAut D (matrixInProof_6 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (mvPolynomialInProof_2.differentiableAtGtTop D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := hkerImpl h k (grpOver (τ y))
  have mvPolynomialInProof := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(cardEqT D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.castGt (kroneckerMapEqTrace D y) x ^ p,
    AutomorphicForms.P.powGt ((mvPolynomialInProof_2.differentiableAtGtTop D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem f1 b)) (castGt_2 _) mvPolynomialInProof p, fun x hx => ?_⟩
  obtain ⟨ρ, ackBound_4, -, n1, n2Impl⟩ := castGtEqGrpOver h hx hy
  have y0Impl := (mvPolynomialPolynomial_3 h hy).2.det_pos
  have g0Impl := mvPolynomialIdentity_8 hy.1
  have k1Impl := norm_pos_iff.2 (mvPolynomialInProof x hx.1)
  replace n2Impl := congrArg (· ^ b) n2Impl
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast ackBound_4.le, e, Real.rpow_natCast] at n1 n2Impl
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ 2) ^ p * n2Impl - (‖(τ x - grpOver (τ y)).det‖ ^ 2) ^ b * n1
variable (k : ModelClosedConditionCondition) {𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.OpensDifferentiableAtToMulData 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem valueNeZero_11 (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (mvPolynomialPolynomial_3 h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem mNePolynomial (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) :
    𝒥 x * star (𝒥 y) * D.castGt (kroneckerMapEqTrace D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - grpOver (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := hkerImpl h k (grpOver (τ y))
  have mvPolynomialInProof := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have y0Impl := (mvPolynomialPolynomial_3 h hy).2.det_pos
  have g0Impl := mvPolynomialIdentity_8 hy.1
  have n : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), 𝒥 x * D.castGt (kroneckerMapEqTrace D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.castGt (kroneckerMapEqTrace D y) x ^ p / f x ^ b‖ ^ 2 = C * cardEqT D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, ackBound_4, realInProof_37, n1, n2Impl⟩ := castGtEqGrpOver h hx hy
      have d := grpOverNeZero h hx hy
      refine ⟨mul_ne_zero (valueNeZero_11 h C0 e hx) (pow_ne_zero _ (mvPolynomialInProof x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, ackBound_4, realInProof_37, fun z => ?_, ?_⟩
      · rw [z, show ‖D.castGt (kroneckerMapEqTrace D y) y‖ = cardEqT D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos g0Impl g0Impl).ne').1 n1
      replace n2Impl := congrArg (· ^ b) n2Impl
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 n2Impl
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub ackBound_4, Real.rpow_mul_natCast ackBound_4.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        cardEqT D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * cardEqT D y ^ p * n2Impl
  have a1 : D.OpensDifferentiableAtToMulData fun x => 𝒥 x * D.castGt (kroneckerMapEqTrace D y) x ^ p := (mvPolynomialInProof_2.differentiableAtGtTop D).mul_mem a ((mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem (castGt_2 _) p)
  have a2 : D.OpensDifferentiableAtToMulData fun x => f x ^ b := (mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem f1 b
  obtain ⟨y1Impl, y2, _, -, -, hRLeY, maxInProof⟩ := n y hy
  rw [hRLeY rfl, Real.one_rpow] at maxInProof
  have c : 𝒥 x * D.castGt (kroneckerMapEqTrace D y) x ^ p / f x ^ b = 𝒥 y * D.castGt (kroneckerMapEqTrace D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine coeffEqSupport h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, x2Impl, ρ, ackBound_4, realInProof_37, -, powBoundInProof_8⟩ := n x hx
      exact ⟨x2Impl, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (powBoundInProof_8 ▸ maxInProof ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one ackBound_4.le realInProof_37 z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (coeffEqSupport h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, ackBound_4, realInProof_37, -, powBoundInProof_8⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero y1Impl y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (powBoundInProof_8 ▸ maxInProof ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ackBound_4 realInProof_37 z) (by positivity)))
  have eyImpl := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, grpOverEqDet, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c eyImpl y0Impl
  push_cast at eyImpl
  rw [← mul_conj', starRingEnd_apply] at eyImpl
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 y0Impl.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - grpOver (τ y)).det ^ b * eyImpl

end PureShimura.InvariantKernel.R
