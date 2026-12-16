import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.SiegelSubdomainBounds.SubdomainZilberPink.IsOpenMemTarget

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.P
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory SubdomainZilberPink.submoduleInProof_10
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition EqvSymCondition SubfieldCountableCondition)
open PureShimura.Lie (PtsBijOnCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData BasisDifferentiableCondition)
variable {D : Dt} {y y₁ : MatrixMvPolynomialCondition D.n ℝ} {M : ℕ}

theorem hasSumInProof {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem idealIdentity_19 {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : IsUnitCondition D (idealIdentity ℝ γ) := ⟨isUnit_det_of_right_inverse (idealIdentityIdentity γ).1, idealIdentityIdentity_3 h⟩
theorem existsArithmeticActionSqrtBound (hc : PtsBijOnCondition) : ∃ C, 0 ≤ C ∧ ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ y‖)) := by
  obtain ⟨C, h⟩ := sqrtBound (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (idealIdentity ℝ γ * e) ⟨by rw [det_mul]; exact (idealIdentity_19 a).1.mul u, L.MvPolynomialIsHomogeneousCondition.mul (idealIdentityIdentity_3 a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : FlipCondition D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (idealIdentity ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arithmeticAction]
  ring

theorem vEqAlgebraicIndependent (lv : F.CanonicalHeightsImpl) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.subMembership M) (e : arithmeticAction γ.1 y = y) : γ = 1 := by
  have a := matrixIdentity_77 (idealIdentity_19 (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : idealIdentity ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show idealIdentity ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (idealIdentityIdentity γ.1).1, b] at a
  have z := castRingHomIdentity (mvPolynomialEqAeval hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem summableGt (c : MatrixIsOpenConvexIsConnectedData D) {ι : Type} {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i, D.OpensDifferentiableAtToMulData (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.castGtDet ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨pullIffMono c (l := atTop) (elimGt_7 h) fun K k1Impl k2Impl => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := k2Impl.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (k1Impl hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem continuousOnInProof_11 (ch : EqvSymCondition) : ContinuousOn (cardEqT D) D.X :=
  ((((continuousInProof_33 _).comp ((continuousInProof_43.comp continuousInProof_5).matrix_mul continuousInProof_5)).matrix_det.norm).comp_continuousOn ((ch D).1 _ mvPolynomialEqSum).1).congr
    fun y _ => ofApplyEqRange y

variable (M y₁) in
def jjImpl (γ : D.subMembership M) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y / D.castGt (kroneckerMapEqTrace D y₁) y
def evalGtIdentity (h : y₁ ∈ D.X) (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := √(cardEqT (normLeC h) y)
theorem valueNonneg_353 (h : y₁ ∈ D.X) (y : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ evalGtIdentity h y := Real.sqrt_nonneg _
theorem castGtEqSum (H : D.subMembership M → ℂ) (k : ℕ) : (∑' γ, H γ / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k) * D.castGt (kroneckerMapEqTrace D y₁) y ^ k =
    ∑' γ, H γ / jjImpl y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, jjImpl, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure filterInProof_5 : Prop where
  cn : BasisAevalIdentityCondition
  ch : EqvSymCondition
  auImpl : SubfieldCountableCondition
  hc : PtsBijOnCondition
  addBound_2 : BasisDifferentiableCondition
  lv : F.CanonicalHeightsImpl
variable (H : filterInProof_5) (h₁ : y₁ ∈ D.X)
include H
theorem filterInProof_5.subgroupEquiv_2 (γ : D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem castGtEqMul (hy : y ∈ D.X) : (‖D.castGt (kroneckerMapEqTrace D y₁) y‖ * evalGtIdentity h₁ y) ^ 2 = cardEqT D y * cardEqT D y₁ := by
  rw [mul_pow, evalGtIdentity, Real.sq_sqrt (show 0 ≤ cardEqT (normLeC h₁) y from norm_nonneg _), mul_comm, mul_comm (cardEqT D y)]
  exact cardEqLinearMap H.ch H.auImpl h₁ hy
include h₁
theorem castGtNeZero_3 (hy : y ∈ D.X) : D.castGt (kroneckerMapEqTrace D y₁) y ≠ 0 := fun z =>
  (mul_pos (valuePos_30 H.ch H.auImpl hy) (valuePos_30 H.ch H.auImpl h₁)).ne' (by rw [← castGtEqMul H h₁ hy, z]; simp)
theorem oneStrictBound_115 (hy : y ∈ D.X) (ne : y ≠ y₁) : evalGtIdentity h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← cardEqLinearMap H.ch H.auImpl h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (castGtNeZero_3 H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem subEqZero_12 : evalGtIdentity h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (valuePos_30 H.ch H.auImpl h₁).ne')
  ((cardEqLinearMap H.ch H.auImpl h₁ h₁).trans (by ring)))

theorem ackBound : PowBoundAddBoundLamSqLeData D.X (fun γ : D.subMembership M => arithmeticAction γ.1) (jjImpl y₁ M) (evalGtIdentity h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := arithmeticActionMembership (H.subgroupEquiv_2 γ) hy
  one y _ := arithmeticActionEqEval y
  mul γ δ y hy := ⟨arithmeticActionIdentity _ _ y, by
    have := castGtNeZero_3 H h₁ (arithmeticActionMembership (H.subgroupEquiv_2 δ) hy)
    rw [jjImpl, jjImpl, jjImpl, Subgroup.coe_mul, mulIdentity_14, ← mul_assoc, (valuationSubringValuation H.cn (H.subgroupEquiv_2 δ) hy).2.1, (valuationSubringValuation H.cn (H.subgroupEquiv_2 δ) hy).2.1 (kroneckerMapEqTrace D y₁)]
    field_simp⟩
  aevalIdentity γ y hy := by
    have a := norm_pos_iff.2 (castGtNeZero_3 H h₁ hy)
    rw [jjImpl, (valuationSubringValuation H.cn (H.subgroupEquiv_2 γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (valueNonneg_353 h₁ _)) (norm_nonneg _))
      (mul_nonneg (valueNonneg_353 h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, castGtEqMul H h₁ (arithmeticActionMembership (H.subgroupEquiv_2 γ) hy), mul_comm (evalGtIdentity h₁ y), castGtEqMul H h₁ hy, ← (valuationSubringValuation H.cn (H.subgroupEquiv_2 γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (valuePos_30 (D := normLeC h₁) H.ch H.auImpl ((connectedComponentInEqCastGtEq h₁).ge hy)), logBound_2 y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (normLeC h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((connectedComponentInEqCastGtEq h₁).ge hy)
    rw [evalGtIdentity, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := existsArithmeticActionSqrtBound (D := D) H.hc
    have n := fun γ : D.subMembership M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := summableGtPow (fun (γ : D.subMembership M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.subgroupEquiv_2 γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (logBound_2 y) (logBound_2 (arithmeticAction γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem powerSeriesEqTeichmuller (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.subMembership M → MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ γ, D.OpensDifferentiableAtToMulData (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k) ∈ D.castGtDet ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k) * D.castGt (kroneckerMapEqTrace D y₁) y ^ k) (F 1) atTop O := by
  have K := ackBound (M := M) H h₁
  have cm : ContinuousOn (evalGtIdentity h₁) D.X := ((continuousOnInProof_11 (D := normLeC h₁) H.ch).mono (connectedComponentInEqCastGtEq h₁).ge).sqrt
  obtain ⟨r, tendstoGtAtTop, r1, o⟩ := K.isOpenMemTarget (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (subEqZero_12 H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => oneStrictBound_115 H h₁ (K.mem γ y₁ h₁) fun z => e (vEqAlgebraicIndependent H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [castGtEqSum]; exact K.valuationIdentity_2 b tendstoGtAtTop r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.addBound_2 D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.summableLeNorm b] with k ⟨u, q, hu, e⟩
  refine summableGt c (fun γ => powGt (hF γ) (castGtMembership H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.valueNeZero_11 γ hy)).1) k)
    (hu.mul_right ((|C| / cardEqT D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.idealEqLog (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := castGtEqMul H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (castGtNeZero_3 H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, continuousLinearMapInProof, -, subgroupInProof_2, -⟩ := h y hy
  rw [jjImpl, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have decayLog := (h y₁ h₁).2.1
  generalize ‖D.castGt (kroneckerMapEqTrace D y₁) y‖ * evalGtIdentity h₁ y = ν at a s p
  generalize cardEqT D y = G at s g2 continuousLinearMapInProof subgroupInProof_2
  generalize cardEqT D y₁ = G₁ at s g1 decayLog ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ continuousLinearMapInProof g1.le decayLog))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have n2Impl : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := subgroupInProof_2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) n2Impl)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem atTopMemSubMembership (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.castGtDet, ∃ E : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.subringInProof_4 M k (E k) ∧ Bd D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.subMembership M => f (arithmeticAction γ.1 y) / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.castGt (kroneckerMapEqTrace D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.subMembership M, arithmeticAction γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (cardEqT D y * cardEqT D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := powerSeriesEqTeichmuller H h₁ h3
  obtain ⟨c, -⟩ := H.addBound_2 D
  have K := ackBound (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.subMembership M, ∀ y ∈ D.X, ‖f (arithmeticAction γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (logBound_2 y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (arithmeticAction γ.1 y)) (fun γ => (arithmeticActionMembership_2 c (H.subgroupEquiv_2 γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (arithmeticAction γ.1 y) / jjImpl y₁ M γ y ^ k‖ * evalGtIdentity h₁ y ^ k) ^ 2 = ‖∑' γ : D.subMembership M, f (arithmeticAction γ.1 y) /
      D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k‖ ^ 2 * (cardEqT D y * cardEqT D y₁) ^ k := fun k y hy => by
    rw [← castGtEqSum, ← castGtEqMul H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.subMembership M, f (arithmeticAction γ.1 y) / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (arithmeticActionEqEval y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.isBoundedAtImInftyGtModularForm hf.2] with k ⟨m, smImpl⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / cardEqT D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (smImpl y hy).hasSum⟩
    · have l := K.castGtNeSec (h := f) k ⟨δ, hδ⟩ hy
      simp only [evalEqOne, oneLtValuation, ← castGtEqSum] at l
      rw [jjImpl, (valuationSubringValuation H.cn (H.subgroupEquiv_2 ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (castGtNeZero_3 H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (castGtNeZero_3 H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold adjoinEqA; ring))
    · rw [le_div_iff₀ (pow_pos (valuePos_30 H.ch H.auImpl h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold evalGtIdentity; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.aevalIff b hy fun γ => oneStrictBound_115 H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem submoduleSupport : submoduleInProof_10 := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := atTopMemSubMembership H h₁ h3; ⟨_, O, o, fun _ => castGtNeZero_3 H h₁, h⟩
theorem atTopMemSubMembership_2 : ∀ (D : Dt) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : FlipCondition D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.castGt g y₁‖ = cardEqT D y₁ ∧ ∀ f ∈ D.castGtDet, ∃ E : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ᶠ k in atTop, D.subringInProof_4 M k (E k) ∧ Bd D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.castGt g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.subMembership M, arithmeticAction γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (cardEqT D y * cardEqT D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := atTopMemSubMembership H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem addBoundContinuous_2 : AtTopDetCondition := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := powerSeriesEqTeichmuller H h₁ h3
  obtain ⟨c, -⟩ := H.addBound_2 D
  obtain ⟨C, C0, h⟩ := existsArithmeticActionSqrtBound (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := existsNeZeroInjective ((affineHeightIdeal.existsFilterSubmatrix fun y : D.X => (h' y y.2).2.2.2.2).map (continuousInProof_5.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (adjoinEqA D γ.1⁻¹ * E D (arithmeticAction γ.1 y)) i j)
    (fun γ => (arithmeticActionMembership_2 c (H.subgroupEquiv_2 γ) (((aInProof_2.const (adjoinEqA D γ.1⁻¹)).mul (matrixSumApply H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := arithmeticActionMembership (H.subgroupEquiv_2 γ) hy
      have a := h _ (H.subgroupEquiv_2 γ⁻¹) _ m i
      rw [← arithmeticActionIdentity, Subgroup.coe_inv, inv_mul_cancel, arithmeticActionEqEval] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.subMembership M, (adjoinEqA D γ.1⁻¹ * E D (arithmeticAction γ.1 y)) i j / D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k
  have l : Tendsto (fun k => D.castGt (kroneckerMapEqTrace D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (adjoinEqA D 1⁻¹ * E D (arithmeticAction 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from idealIdentityEqOne, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (chartMulIdentity H.ch H.auImpl h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.subMembership M => (D.castGt (kroneckerMapEqTrace D y₁ * adjoinEqA D γ.1) y ^ k)⁻¹ • (adjoinEqA D γ.1⁻¹ * E D (arithmeticAction γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    hasSumInProof ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (hasSumInProof hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (arithmeticActionMembership (H.subgroupEquiv_2 ⟨δ, hδ⟩) hy)).unique (hasSumInProof ((((Equiv.mulRight (⟨δ, hδ⟩ : D.subMembership M)).hasSum_iff.2
        (hs y hy)).mul_left (adjoinEqA D δ)).const_smul (D.castGt (adjoinEqA D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (valuationStrictBound hy (mulEqArithmeticAction (H.subgroupEquiv_2 γ)).1 ((mulEqArithmeticAction (H.subgroupEquiv_2 γ)).2.2 y hy)).b
    rw [show (adjoinEqA D γ.1)⁻¹ = adjoinEqA D γ.1⁻¹ from inv_eq_right_inv (idealIdentityIdentity γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (chartMulIdentity H.ch H.auImpl (arithmeticActionMembership (H.subgroupEquiv_2 γ) hy)).a,
      ← mul_assoc (adjoinEqA D _), sub_mul, one_mul, mulIdentity_62 m, sub_self, smul_zero]
  · have z := valuationSubringValuation (γ := δ) H.cn (H.subgroupEquiv_2 ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, arithmeticActionIdentity]
    rw [← mul_assoc (adjoinEqA D δ), ← mulIdentity_14, _root_.mul_inv_rev, mul_inv_cancel_left, mulIdentity_14, ← mul_assoc (kroneckerMapEqTrace D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end PureShimura.AutomorphicForms.P
