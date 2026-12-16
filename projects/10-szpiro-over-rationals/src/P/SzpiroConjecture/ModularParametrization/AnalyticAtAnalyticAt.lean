module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

@[expose] public section

namespace Corollaries

open Filter Topology PowerSeries

section Taylor

private def HasSumMvPowerSeriesCondition_2 (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma HasSumMvPowerSeriesCondition_2.hasFPowerSeriesAtGtCoeff {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma HasSumMvPowerSeriesCondition_2.analyticAtInProof_7 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) : AnalyticAt ℂ f 0 :=
  h.hasFPowerSeriesAtGtCoeff.analyticAt

private lemma HasSumMvPowerSeriesCondition_2.isomorphicImpl {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) (h' : HasSumMvPowerSeriesCondition_2 f s') :
    s = s' := by
  have e := h.hasFPowerSeriesAtGtCoeff.eq_formalMultilinearSeries h'.hasFPowerSeriesAtGtCoeff
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma HasSumMvPowerSeriesCondition_2.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) (e : f =ᶠ[𝓝 0] g) :
    HasSumMvPowerSeriesCondition_2 g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma HasSumMvPowerSeriesCondition_2.summableGtCoeff {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.hasFPowerSeriesAtGtCoeff
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma eventuallyOfForallGt_2 (c : ℂ) : HasSumMvPowerSeriesCondition_2 (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma HasSumMvPowerSeriesCondition_2.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : HasSumMvPowerSeriesCondition_2 f s) (hg : HasSumMvPowerSeriesCondition_2 g t) :
    HasSumMvPowerSeriesCondition_2 (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma HasSumMvPowerSeriesCondition_2.intermediateFieldGt {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : HasSumMvPowerSeriesCondition_2 f s) (hg : HasSumMvPowerSeriesCondition_2 g t) :
    HasSumMvPowerSeriesCondition_2 (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma HasSumMvPowerSeriesCondition_2.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : HasSumMvPowerSeriesCondition_2 f s) (hg : HasSumMvPowerSeriesCondition_2 g t) :
    HasSumMvPowerSeriesCondition_2 (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.summableGtCoeff, hg.summableGtCoeff] with q h1 h2 n1 n2Impl
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl existsDenCast => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at existsDenCast
    rw [← existsDenCast, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2Impl]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 n2Impl).of_norm.hasSum

private lemma HasSumMvPowerSeriesCondition_2.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) (n : ℕ) :
    HasSumMvPowerSeriesCondition_2 (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using eventuallyOfForallGt_2 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def iteratedDerivFactorial (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma existsBallAnalyticOnNhdFilter {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasSumMvPowerSeriesCondition_2 f (iteratedDerivFactorial f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [iteratedDerivFactorial, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma constantCoeffIdentity_28 (f : ℂ → ℂ) : constantCoeff (iteratedDerivFactorial f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [iteratedDerivFactorial]

private lemma HasSumMvPowerSeriesCondition_2.derivPowerSeries {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : HasSumMvPowerSeriesCondition_2 f s) :
    HasSumMvPowerSeriesCondition_2 (deriv f) (PowerSeries.derivative s) := by
  have hf := h.analyticAtInProof_7
  have hs : s = iteratedDerivFactorial f := h.isomorphicImpl (existsBallAnalyticOnNhdFilter hf)
  suffices e : PowerSeries.derivative s = iteratedDerivFactorial (deriv f) by
    rw [e]; exact existsBallAnalyticOnNhdFilter hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [iteratedDerivFactorial, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section EtaleCoordinates_2

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def toAffinePoint_4 (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def toAffinePoint_5 (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * toAffinePoint_4 W L z - W.a₃) / 2

private noncomputable def toAffinePoint_28 (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def toAffinePoint_30 (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * toAffinePoint_28 W L z - W.a₃ * z ^ 3) / 2

private noncomputable def corollariesInProof_521 (z : ℂ) : ℂ := -(z * toAffinePoint_28 W L z) / toAffinePoint_30 W L z

private noncomputable def corollariesInProof_457 (z : ℂ) : ℂ := -z ^ 3 / toAffinePoint_30 W L z

private lemma weierstrassPExceptEqWeierstrassP (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma derivWeierstrassPExceptEqDeriv (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma xRepIdentity_4 {z : ℂ} (hz : z ≠ 0) : toAffinePoint_28 W L z = z ^ 2 * toAffinePoint_4 W L z := by
  rw [toAffinePoint_28, weierstrassPExceptEqWeierstrassP, toAffinePoint_4]
  field_simp
  ring

private lemma powIdentity_658 {z : ℂ} (hz : z ≠ 0) : toAffinePoint_30 W L z = z ^ 3 * toAffinePoint_5 W L z := by
  rw [toAffinePoint_30, xRepIdentity_4 W L hz, derivWeierstrassPExceptEqDeriv, toAffinePoint_5]
  field_simp
  ring

private lemma oneIdentity_357 : toAffinePoint_28 W L 0 = 1 := by simp [toAffinePoint_28]

private lemma oneIdentityEq : toAffinePoint_30 W L 0 = -1 := by
  simp [toAffinePoint_30, oneIdentity_357]

private lemma analyticAtInProof_70 : AnalyticAt ℂ (toAffinePoint_28 W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold toAffinePoint_28
  fun_prop

private lemma analyticAtInProof_57 : AnalyticAt ℂ (toAffinePoint_30 W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := analyticAtInProof_70 W L
  unfold toAffinePoint_30
  fun_prop

private lemma analyticAtInProof_68 : AnalyticAt ℂ (corollariesInProof_521 W L) 0 :=
  (analyticAt_id.mul (analyticAtInProof_70 W L)).neg.div (analyticAtInProof_57 W L)
    (by rw [oneIdentityEq]; norm_num)

private lemma analyticAtInProof_54 : AnalyticAt ℂ (corollariesInProof_457 W L) 0 :=
  (analyticAt_id.pow 3).neg.div (analyticAtInProof_57 W L) (by rw [oneIdentityEq]; norm_num)

private lemma corollariesEqZero : corollariesInProof_521 W L 0 = 0 := by simp [corollariesInProof_521]

private lemma corollariesEqZero_4 : corollariesInProof_457 W L 0 = 0 := by simp [corollariesInProof_457]

private lemma powIdentityMulDivMulLeftEq {z : ℂ} (hz : z ≠ 0) : corollariesInProof_521 W L z = -toAffinePoint_4 W L z / toAffinePoint_5 W L z := by
  rw [corollariesInProof_521, xRepIdentity_4 W L hz, powIdentity_658 W L hz]
  calc -(z * (z ^ 2 * toAffinePoint_4 W L z)) / (z ^ 3 * toAffinePoint_5 W L z)
      = z ^ 3 * -toAffinePoint_4 W L z / (z ^ 3 * toAffinePoint_5 W L z) := by ring
    _ = -toAffinePoint_4 W L z / toAffinePoint_5 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma powIdentityMulDivMulLeftEq_2 {z : ℂ} (hz : z ≠ 0) : corollariesInProof_457 W L z = -1 / toAffinePoint_5 W L z := by
  rw [corollariesInProof_457, powIdentity_658 W L hz]
  calc -z ^ 3 / (z ^ 3 * toAffinePoint_5 W L z) = z ^ 3 * -1 / (z ^ 3 * toAffinePoint_5 W L z) := by ring
    _ = -1 / toAffinePoint_5 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma powIdentity_1045 (hW : CorollariesCondition_2 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    toAffinePoint_5 W L z ^ 2 + W.a₁ * toAffinePoint_4 W L z * toAffinePoint_5 W L z + W.a₃ * toAffinePoint_5 W L z =
      toAffinePoint_4 W L z ^ 3 + W.a₂ * toAffinePoint_4 W L z ^ 2 + W.a₄ * toAffinePoint_4 W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [toAffinePoint_5, toAffinePoint_4, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end EtaleCoordinates_2

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma hasDerivAtWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma hasDerivAtDerivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma derivEqWeierstrassP_2 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hzeroImpl : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := hasDerivAtWeierstrassP L hz
  have h1 := ((hasDerivAtDerivWeierstrassP L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hzeroImpl
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma powIdentity_750 (X Y D Q : ℂ) (hY : Y ≠ 0) (hYEqMul : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * hYEqMul
  subst hD hQ
  have key : (-(2 * Y + W.a₁ * X + W.a₃) * Y - -X * ((6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24 -
      W.a₁ * (2 * Y + W.a₁ * X + W.a₃)) / 2)) / Y ^ 2 -
      (1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2) =
      -3 * (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) /
        Y ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, mul_zero, zero_div]

private lemma powIdentity_1003 (X Y : ℂ) (hY : Y ≠ 0)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    -1 / Y = (-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) + W.a₂ * (-X / Y) ^ 2 * (-1 / Y) +
      W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 + W.a₆ * (-1 / Y) ^ 3 := by
  have key : -1 / Y - ((-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) +
      W.a₂ * (-X / Y) ^ 2 * (-1 / Y) + W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 +
      W.a₆ * (-1 / Y) ^ 3) =
      -(Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) / Y ^ 3 := by
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, neg_zero, zero_div]

private lemma latticeNeDerivWeierstrassPExcept : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    toAffinePoint_30 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((analyticAtInProof_57 W L).continuousAt.eventually_ne (by rw [oneIdentityEq]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma latticeNeDerivWeierstrassP {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    toAffinePoint_30 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ toAffinePoint_5 W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [powIdentity_658 W L hz, h, mul_zero]
  · rw [derivWeierstrassPExceptEqDeriv, h]
    field_simp
    ring

private lemma distLeAdd_34 (hW : CorollariesCondition_2 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    corollariesInProof_457 W L z = corollariesInProof_521 W L z ^ 3 + W.a₁ * corollariesInProof_521 W L z * corollariesInProof_457 W L z +
      W.a₂ * corollariesInProof_521 W L z ^ 2 * corollariesInProof_457 W L z + W.a₃ * corollariesInProof_457 W L z ^ 2 +
      W.a₄ * corollariesInProof_521 W L z * corollariesInProof_457 W L z ^ 2 + W.a₆ * corollariesInProof_457 W L z ^ 3 := by
  filter_upwards [latticeNeDerivWeierstrassPExcept W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [corollariesEqZero, corollariesEqZero_4]
  obtain ⟨hIntermediateFieldMembership, hy, -⟩ := latticeNeDerivWeierstrassP W L hz hg
  rw [powIdentityMulDivMulLeftEq W L hz, powIdentityMulDivMulLeftEq_2 W L hz]
  exact powIdentity_1003 W _ _ hy (powIdentity_1045 W L hW hIntermediateFieldMembership)

private lemma hasDerivAtInProof_6 : HasDerivAt (corollariesInProof_521 W L) 1 0 := by
  have hX := (analyticAtInProof_70 W L).differentiableAt.hasDerivAt
  have hY := (analyticAtInProof_57 W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [oneIdentityEq]; norm_num)
  have e : corollariesInProof_521 W L = fun z => -(z * toAffinePoint_28 W L z) / toAffinePoint_30 W L z := rfl
  rw [e]
  convert h using 1
  simp [oneIdentity_357, oneIdentityEq]

private lemma hasDerivAtInProof_12 (hW : CorollariesCondition_2 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (corollariesInProof_521 W L) (1 - W.a₁ * corollariesInProof_521 W L z - W.a₂ * corollariesInProof_521 W L z ^ 2 -
      2 * W.a₃ * corollariesInProof_457 W L z - 2 * W.a₄ * corollariesInProof_521 W L z * corollariesInProof_457 W L z -
      3 * W.a₆ * corollariesInProof_457 W L z ^ 2) z := by
  filter_upwards [latticeNeDerivWeierstrassPExcept W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [corollariesEqZero, corollariesEqZero_4] using hasDerivAtInProof_6 W L
  obtain ⟨hIntermediateFieldMembership, hy, hD⟩ := latticeNeDerivWeierstrassP W L hz hg
  have hP := hasDerivAtWeierstrassP L hIntermediateFieldMembership
  have hX : HasDerivAt (toAffinePoint_4 W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (toAffinePoint_5 W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((hasDerivAtDerivWeierstrassP L hIntermediateFieldMembership).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -toAffinePoint_4 W L u / toAffinePoint_5 W L u) =ᶠ[𝓝 z] corollariesInProof_521 W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hIntermediateFieldMembership] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [powIdentityMulDivMulLeftEq W L hu0]
  rw [powIdentityMulDivMulLeftEq W L hz, powIdentityMulDivMulLeftEq_2 W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine powIdentity_750 W _ _ _ _ hy rfl ?_ (powIdentity_1045 W L hW hIntermediateFieldMembership)
  rw [derivEqWeierstrassP_2 L hIntermediateFieldMembership hD, hW.1, toAffinePoint_4]
  ring

private lemma filterUpwardsEqOrNeEq : ∀ᶠ z in 𝓝 (0 : ℂ), corollariesInProof_457 W L z = latticeDerivWeierstrassP W L z := by
  filter_upwards [latticeNeDerivWeierstrassPExcept W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [corollariesEqZero_4, latticeDerivWeierstrassP, L.lattice.zero_mem]
  obtain ⟨hIntermediateFieldMembership, -, -⟩ := latticeNeDerivWeierstrassP W L hz hg
  simp only [latticeDerivWeierstrassP, hIntermediateFieldMembership, ↓reduceIte]
  rw [powIdentityMulDivMulLeftEq_2 W L hz, toAffinePoint_5, toAffinePoint_4, div_div_eq_mul_div]
  ring

end Derivative

theorem analyticAtAnalyticAt_3 : WeierstrassCurvePeriodPairCondition_14 := by
  intro W L hW φ g hConstantCoeffEqZero hg
  have sg : HasSumMvPowerSeriesCondition_2 g φ := hg
  have hAnalyticAtIdentity_5 : AnalyticAt ℂ g 0 := sg.analyticAtInProof_7
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using hConstantCoeffEqZero
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using hAnalyticAtIdentity_5.continuousAt.tendsto
  set t := corollariesInProof_521 W L ∘ g
  set w := corollariesInProof_457 W L ∘ g
  have hAnalyticAtIdentity_20 : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (corollariesInProof_521 W L) (g 0) by rw [hg0]; exact analyticAtInProof_68 W L).comp hAnalyticAtIdentity_5
  have hAnalyticAtIdentity_26 : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (corollariesInProof_457 W L) (g 0) by rw [hg0]; exact analyticAtInProof_54 W L).comp hAnalyticAtIdentity_5
  have st := existsBallAnalyticOnNhdFilter hAnalyticAtIdentity_20
  have equivPerm := existsBallAnalyticOnNhdFilter hAnalyticAtIdentity_26
  set existsSubalgebraIsAlgebraic := iteratedDerivFactorial t
  set ws := iteratedDerivFactorial w
  refine ⟨(existsSubalgebraIsAlgebraic, ws), ?_, ?_, ?_⟩
  · unfold ConstantCoeffCondition
    refine ⟨?_, ?_, ?_⟩
    · simp [existsSubalgebraIsAlgebraic, constantCoeffIdentity_28, t, hg0, corollariesEqZero]
    · simp [ws, constantCoeffIdentity_28, w, hg0, corollariesEqZero_4]
    · have placeValuationIdentity := (((((st.pow 3).add (((eventuallyOfForallGt_2 W.a₁).mul st).mul equivPerm)).add
        (((eventuallyOfForallGt_2 W.a₂).mul (st.pow 2)).mul equivPerm)).add ((eventuallyOfForallGt_2 W.a₃).mul (equivPerm.pow 2))).add
        (((eventuallyOfForallGt_2 W.a₄).mul st).mul (equivPerm.pow 2))).add ((eventuallyOfForallGt_2 W.a₆).mul (equivPerm.pow 3))
      refine equivPerm.isomorphicImpl (placeValuationIdentity.congr ?_)
      filter_upwards [hgt.eventually (distLeAdd_34 W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold ConstantCoeffPowerSeriesCondition
    refine ⟨hConstantCoeffEqZero, ?_⟩
    have sU := (((((eventuallyOfForallGt_2 1).intermediateFieldGt ((eventuallyOfForallGt_2 W.a₁).mul st)).intermediateFieldGt
      ((eventuallyOfForallGt_2 W.a₂).mul (st.pow 2))).intermediateFieldGt
      (((eventuallyOfForallGt_2 2).mul (eventuallyOfForallGt_2 W.a₃)).mul equivPerm)).intermediateFieldGt
      ((((eventuallyOfForallGt_2 2).mul (eventuallyOfForallGt_2 W.a₄)).mul st).mul equivPerm)).intermediateFieldGt
      (((eventuallyOfForallGt_2 3).mul (eventuallyOfForallGt_2 W.a₆)).mul (equivPerm.pow 2))
    have e := (st.derivPowerSeries).isomorphicImpl ((sg.derivPowerSeries.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (hasDerivAtInProof_12 W L hW),
      hAnalyticAtIdentity_5.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact equivPerm.congr (hgt.eventually (filterUpwardsEqOrNeEq W L))

end Corollaries
