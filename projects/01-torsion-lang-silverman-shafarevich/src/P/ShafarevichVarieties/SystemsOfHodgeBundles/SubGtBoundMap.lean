import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.TransitionMap

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace ProjectiveVarieties.Hodge
namespace BallDifferentiableOnCondition

theorem semiconjByMulAssoc {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : AevalLagrangeCondition n T) (a : U * U' = 1) (b : U' * U = 1) :
    AevalLagrangeCondition n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold AevalLagrangeCondition at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem addEqMul_76 (L : ProjectiveVarietiesCondition_7) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : AevalLagrangeCondition n T) (w : submoduleInProof_3 T X (-2)) (k : ℕ) :
    (1 - linearMapIff n (k + 1) T) * X * linearMapIff n (k + 1) T = X * degreeOfEqMinpoly n k T ∧ degreeOfEqMinpoly n k T * X * linearMapIff n k T = degreeOfEqMinpoly n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (degreeOfEqMinpoly n k T) (linearMapIff n k T) := supportIdentity o k
  have e : linearMapIff n (k + 1) T = linearMapIff n k T + degreeOfEqMinpoly n k T := sum_range_succ _ _
  have a : linearMapIff n (k + 1) T * X = X * linearMapIff n k T := by
    rw [linearMapIff, linearMapIff, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (linearMapIff n k T + degreeOfEqMinpoly n k T) - X * r.hcoordEachInl - X * r.matrixMvPolynomial_3
  · linear_combination (norm := noncomm_ring) -degreeOfEqMinpoly n k T * a + r.morGt_2 * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem submoduleStar {T X : A} (h : star T = T) (w : submoduleInProof_3 T X (-2)) : submoduleInProof_3 T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold submoduleInProof_3
  rw [← neg_inj, ← this, neg_sub]

theorem starIdentity_70 (L : ProjectiveVarietiesCondition_7) {T : A} (h : star T = T) : (∀ k, star (degreeOfEqMinpoly n k T) = degreeOfEqMinpoly n k T) ∧ star (mvPolynomialPolynomial_3 n T) = mvPolynomialPolynomial_3 n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem isTranscendenceBasisInProof (h : BijectiveCondition ExpLogCondition_2 n O N θ U U') (hs : s ∈ O) :
    BijectiveCondition ExpLogCondition_2 n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.grImpl, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem atTopAlgebraMap (h : BijectiveCondition ExpLogCondition_2 n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      MatrixAlgCondition n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have cjImpl : ∀ t ∈ O, ∀ (X : A) (c : ℂ), submoduleInProof_3 (N t) X c → submoduleInProof_3 (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold submoduleInProof_3 at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => semiconjByMulAssoc (h.grImpl t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨cjImpl t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := cjImpl t ht _ _ (submoduleStar (h.grImpl t ht).2 (h.wt t ht v))
    change submoduleInProof_3 _ (-(U t * star (θ t v) * U' t)) 2
    unfold submoduleInProof_3 at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem sMemEval [FiniteDimensional ℂ B] (rationalPointAlgebraicNumbersMem : NormedAddCommGroupNormedSpace_18) (L : ProjectiveVarietiesCondition_7) (fd : NormedRingNormedAlgebraCondition_2) (submoduleInProof_71 : NormedRingNormedAlgebraCondition)
    (h : BijectiveCondition ExpLogCondition_2 n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (primrecGtUnpair : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, AnalyticAtCondition_2 (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * degreeOfEqMinpoly n 0 (N t) = degreeOfEqMinpoly n 0 (N s) * U t * degreeOfEqMinpoly n 0 (N t)) ∧
    submoduleMvPowerSeries s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := atTopAlgebraMap h
  have valueEqZero_22 := fun t ht => (L A n _).2.2.1 (mv.grImpl t ht)
  have lamIdentity := fun t ht => (L A n _).2.2.1 (h.grImpl t ht).1
  have hStarMul := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G EvalEvalCondition submonoidInProof G2 using fun k => submoduleInProof_71 B A O (fun t => linearMapIff n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (supportIdentity (valueEqZero_22 t ht).1 k).hcoordEachInl) (hStarMul k) s hs
  have isBigOInProof_2 := subGt_34 (s := s) (θ s)
  have hSubGt_3 : ∀ k, submoduleMvPowerSeries s 1 fun t => linearMapIff n k (U t * N t * U' t) - linearMapIff n k (N s) := fun k => by
    have := normRightCongrRight (hStarMul k s hs).isBigO
    simp only [e1, e2, u1, primrecGtUnpair, one_mul, mul_one] at this
    exact (this.add (((isBigOInProof_2.isAlgClosedIsLocalRing _).fderivEqZero _).add ((isBigOInProof_2.star.existsCharZeroIsAlgClosed.isAlgClosedIsLocalRing _).fderivEqZero _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, primrecGtUnpair, one_mul, mul_one] at EvalEvalCondition submonoidInProof G2
  have instLogDetMax : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := rationalPointAlgebraicNumbersMem B A (G k) W w2Impl fun t ht => (w1Impl t ht).1.differentiableWithinAt
    exact mem_of_superset (w2Impl.mem_nhds submoduleExpSym) fun t ht => ⟨(w1Impl t ht).1,
      ((c.contDiffAt (w2Impl.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have hSubGt_2 : ∀ k, submoduleMvPowerSeries s 2 fun t => G k t - linearMapIff n k (N s) - (1 - linearMapIff n k (N s)) * θ s (t - s) * linearMapIff n k (N s) := fun k =>
    (fderivGt_5 ((instLogDetMax k).mono fun _ a => a.1) (instLogDetMax k).self_of_nhds.2).eq fun t => by rw [EvalEvalCondition, submonoidInProof]
  have sc : ∀ k (T : A), linearMapIff n (k + 1) T = linearMapIff n k T + degreeOfEqMinpoly n k T := fun k T => sum_range_succ _ _
  have sqrtInProof_6 : ∀ k, Or (degreeOfEqMinpoly n k (N s)) (linearMapIff n k (N s)) := supportIdentity (lamIdentity s hs).1
  have hat : ∀ t ∈ O, ∀ k, degreeOfEqMinpoly n k (U t * N t * U' t) = U t * degreeOfEqMinpoly n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have hMonoConditionEqInl : ∀ t ∈ O, ∀ k, Or (degreeOfEqMinpoly n k (U t * N t * U' t)) (linearMapIff n k (U t * N t * U' t)) := fun t ht => supportIdentity (valueEqZero_22 t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, subgroupInProof_4 (G k t) (linearMapIff n k (U t * N t * U' t)) (linearMapIff n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have fromBlocksIdentity := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    detEqFromCols (G₁ := G (k + 1) t) (sqrtInProof_6 k) (hMonoConditionEqInl t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => fromBlocksIdentity k
  obtain ⟨sp, sσ⟩ := starIdentity_70 (n := n) L (h.grImpl s hs).2
  have fl : ∀ t ∈ O, ∀ k, mvPolynomialPolynomial_3 n (N s) * degreeOfEqMinpoly n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * degreeOfEqMinpoly n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [primrecGtUnpair, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (lamIdentity t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * mvPolynomialPolynomial_3 n (N t) * (h.inv t ht).2 * degreeOfEqMinpoly n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, mvPolynomialPolynomial_3 n (N s) * degreeOfEqMinpoly n k (N s) = degreeOfEqMinpoly n k (N s) * mvPolynomialPolynomial_3 n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N t) * (U' t * G (k + 1) t) * degreeOfEqMinpoly n k (N s),
    fun t => ∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N s) * ((1 - G k t) * U t) * degreeOfEqMinpoly n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (lamIdentity s hs).2.2.1
    rw [primrecGtUnpair, one_mul, EvalEvalCondition, sc, mul_add, (sqrtInProof_6 k).morGt_2, zero_add, (sqrtInProof_6 k).pp, (sqrtInProof_6 k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (lamIdentity s hs).2.2.1
    rw [u1, mul_one, EvalEvalCondition, mul_sub, (sqrtInProof_6 k).morGt_2, sub_zero, mul_one, (sqrtInProof_6 k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N s) * ((1 - G k t) * U t) * degreeOfEqMinpoly n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N t) * (U' t * G (k + 1) t) * degreeOfEqMinpoly n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          degreeOfEqMinpoly n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * degreeOfEqMinpoly n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, ackBound_2⟩ := a k hk
      have w := ((lamIdentity t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := rangeEqMul_8 (lamIdentity t ht).1 (lamIdentity t ht).2.1 (fun k => degreeOfEqMinpoly n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (addEqMul_76 L (mv.grImpl t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := ackBound_2 v
      have i := (h.inv t ht).2
      generalize linearMapIff n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N s) * ((1 - G k t) * U t) * degreeOfEqMinpoly n k (N t)) = Z at *
      have x1 : U t * θ t v * degreeOfEqMinpoly n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * degreeOfEqMinpoly n k (N t) * U' t * G (k + 1) t
      have x2Impl : Z * θ t v * degreeOfEqMinpoly n k (N t) = degreeOfEqMinpoly n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * degreeOfEqMinpoly n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) x2Impl * (U' t * G (k + 1) t) * degreeOfEqMinpoly n k (N s) +
        degreeOfEqMinpoly n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * degreeOfEqMinpoly n k (N s) +
        degreeOfEqMinpoly n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * degreeOfEqMinpoly n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => instLogDetMax (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (rangeIdentity_135 (lamIdentity t ht).1 (lamIdentity t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (lamIdentity s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (rangeIdentity_135 (lamIdentity s hs).1 (lamIdentity s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (lamIdentity t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.submoduleInProof_65, linearMapIff, sum_range_zero, mul_zero]
      rw [rangeEqMul_8 (lamIdentity t ht).1 (lamIdentity t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => submoduleStar (h.grImpl s hs).2 (w t)
    have sF : ∀ k, star (linearMapIff n k (N s)) = linearMapIff n k (N s) := fun k => by simp only [linearMapIff, star_sum, sp]
    have idealInProof_2 := fun k => term (s := s) (g := fun t => G (k + 1) t * degreeOfEqMinpoly n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => linearMapIff n k (U t * N t * U' t)) (sqrtInProof_6 k) (sp k) (sF k) (lamIdentity s hs).2.2.2.2.1 (cp k)
      (by simp only [linearMapIff, mul_sum, sum_mul, cp])
      (fun t => ((lamIdentity s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((lamIdentity s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (addEqMul_76 L (h.grImpl s hs).1 (w t) k).2) (by
        filter_upwards [fromBlocksIdentity k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (sqrtInProof_6 k).pp], by rw [← mul_assoc, a.2.1, (sqrtInProof_6 k).matrixMvPolynomial_3], b.GP, b.AddSubmonoidAevalCondition, (hMonoConditionEqInl t ht k).hcoordEachInl, ?_⟩
        have : star (mvPolynomialPolynomial_3 n (N s) * linearMapIff n k (U t * N t * U' t)) = mvPolynomialPolynomial_3 n (N s) * linearMapIff n k (U t * N t * U' t) := by
          rw [linearMapIff, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (starIdentity_70 (n := n) L (h.grImpl t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) isBigOInProof_2
      (((hSubGt_2 (k + 1)).fderivEqZero (degreeOfEqMinpoly n k (N s))).eq fun t => by
        rw [(addEqMul_76 L (h.grImpl s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (sqrtInProof_6 k).matrixMvPolynomial_3 + (sqrtInProof_6 k).pp + θ s (t - s) * (sqrtInProof_6 k).pp) (hSubGt_2 k) (hSubGt_3 k)
    refine (submoduleMvPowerSeries.mprInProof (S := range (n + 1)) fun k _ => idealInProof_2 k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, degreeOfEqMinpoly n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold submoduleInProof_3 at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N t) * (U' t * G (k + 1) t) * degreeOfEqMinpoly n k (N s)) =
            ∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N s) * (star (G (k + 1) t) * star (U' t)) * degreeOfEqMinpoly n k (N t) := by
          simp only [star_sum, star_mul, sp, (starIdentity_70 (n := n) L (h.grImpl t ht).2).1, mul_assoc]
        rw [this, rangeIdentity_135 (lamIdentity t ht).1 (lamIdentity t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : mvPolynomialPolynomial_3 n (N s) * star (G (k + 1) t * degreeOfEqMinpoly n k (N s)) * mvPolynomialPolynomial_3 n (N s) * (1 - linearMapIff n k (U t * N t * U' t)) *
            (G (k + 1) t * degreeOfEqMinpoly n k (N s)) = mvPolynomialPolynomial_3 n (N s) * degreeOfEqMinpoly n k (N s) * star (G (k + 1) t) *
              (mvPolynomialPolynomial_3 n (N s) * degreeOfEqMinpoly n k (U t * N t * U' t)) * G (k + 1) t * degreeOfEqMinpoly n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(mvPolynomialPolynomial_3 n (N s) * degreeOfEqMinpoly n k (N s) * star (G (k + 1) t) * mvPolynomialPolynomial_3 n (N s)) * (a k hk).2.2.1 * degreeOfEqMinpoly n k (N s)
        rw [x, fl t ht, (lamIdentity s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * degreeOfEqMinpoly n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), degreeOfEqMinpoly n k (N s) = 1 from (lamIdentity s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * degreeOfEqMinpoly n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (sqrtInProof_6 k).pp

end BallDifferentiableOnCondition

theorem subGtBoundMap : NormedAddCommGroupNormedSpace_18 → ProjectiveVarietiesCondition_7 → NormedRingNormedAlgebraCondition_2 → NormedRingNormedAlgebraCondition → CStarAlgebraBijectiveCondition := by
  intro rationalPointAlgebraicNumbersMem L fd submoduleInProof_71 B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, z1Impl, differentiableAtGtTop, e, o⟩ := BallDifferentiableOnCondition.sMemEval rationalPointAlgebraicNumbersMem L fd submoduleInProof_71 (BallDifferentiableOnCondition.isTranscendenceBasisInProof h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have isBigOInProof_2 := BallDifferentiableOnCondition.subGt_34 (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (BallDifferentiableOnCondition.fderivIdentity (K := fun t => Z t * star (Z t)) ((isBigOInProof_2.mul isBigOInProof_2.star).intermediateFieldGt (isBigOInProof_2.star.mul isBigOInProof_2)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star z1Impl).trans (star_one _), by simpa only [star_star] using differentiableAtGtTop, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (degreeOfEqMinpoly n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end ProjectiveVarieties.Hodge
