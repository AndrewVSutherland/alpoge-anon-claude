import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.TendstoGtBallLog

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

namespace EventuallyLtOfLtLiminfAestronglyTheory

private lemma continuousDetIdentity : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity; fun_prop

private lemma valueNonneg_9 (v : Space N) : 0 ≤ detIdentity v := by
  unfold detIdentity; positivity

private lemma valuePos_31 {v : Space N} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  unfold detIdentity
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hvImpl
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma continuousInProof_54 (y : Space N) : Continuous (measurableEqCons y) := by
  unfold measurableEqCons detIdentity dotProduct; fun_prop

private lemma mulBoundInProof_259 {b e c s : ℝ} (he : 0 ≤ e) (qIdentity : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left qIdentity (abs_nonneg b))

theorem atTopGt (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) (hD : SpaceIooCondition)
    (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (hφ : ContDiffOnCondition φ) (x : Space N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → Space N) (hX : ∀ k, C.NatAbsMinCondition x (X k)) (hClosedBallMembership : ∀ k, X k 0 = x) (liminfInProof : ∀ k, ballDetIdentity (X k) ≤ L)
    (Y : ℂ → Space N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (hBallMembership_10 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.pts)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.NatAbsMinCondition x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.mvPolynomialInProof_4 δ φ ε (X k) ≤ C.mvPolynomialInProof_4 δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hDerivativeIdentity_3 : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have hptImpl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall hDerivativeIdentity_3) isOpen_ball
  have hTendstoIdentity_8 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have hY0Impl : Y 0 = x := by
    have h := hptImpl 0 h0
    simp only [hClosedBallMembership] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => detIdentity (deriv (X k) z) / detIdentity (X k z) with hf
  set g : ℂ → ℝ := fun z => detIdentity (deriv Y z) / detIdentity (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((continuousDetIdentity.tendsto _).comp (hTendstoIdentity_8 z hz)).div ((continuousDetIdentity.tendsto _).comp (hptImpl z hz))
      (valuePos_31 (hBallMembership_10 z hz).1).ne'
  have hDerivIdentity_2 : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (valueNonneg_9 _) (valueNonneg_9 _)
  have hDivNonnegIdentity_2 : ∀ z, 0 ≤ g z := fun z => div_nonneg (valueNonneg_9 _) (valueNonneg_9 _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have hENNRealIdentity_4 : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (ballDetIdentity (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (hDerivIdentity_2 k))).symm
  have hENNRealEqBy : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (ballDetIdentity (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (ballDetIdentity (X k))) atTop := by simp_rw [hENNRealIdentity_4]
  have hLiminfIdentity : liminf (fun k => ENNReal.ofReal (ballDetIdentity (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (liminfInProof k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hDivNonnegIdentity_2)]
    exact (hENNRealEqBy.trans hLiminfIdentity).trans_lt ENNReal.ofReal_lt_top
  have hOneSmulIdentity : C.NatAbsMinCondition x Y := ⟨⟨hY, hBallMembership_10⟩, ⟨1, by rw [one_smul, hY0Impl]⟩, hgi⟩
  have hSubmoduleDistinct : ENNReal.ofReal (ballDetIdentity Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hDivNonnegIdentity_2)
  have hIntegralNonnegIdentity : ∀ k, 0 ≤ ballDetIdentity (X k) := fun k => integral_nonneg (hDerivIdentity_2 k)
  have hIntegralNonnegIdentity_2 : 0 ≤ ballDetIdentity Y := integral_nonneg hDivNonnegIdentity_2
  have hAtTopEqBy_2 : ∀ t > 0, ∀ᶠ k in atTop, ballDetIdentity Y - t ≤ ballDetIdentity (X k) := by
    intro t ht
    by_cases hpos : ballDetIdentity Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (hIntegralNonnegIdentity k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (ballDetIdentity Y - t) < liminf (fun k => ENNReal.ofReal (ballDetIdentity (X k))) atTop := by
        calc ENNReal.ofReal (ballDetIdentity Y - t) < ENNReal.ofReal (ballDetIdentity Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := hSubmoduleDistinct ▸ hENNRealEqBy
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have hTendstoEqBy_3 : Tendsto (fun k => measurableEqCons (X k 0) (deriv (X k) 0)) atTop (𝓝 (measurableEqCons (Y 0) (deriv Y 0))) := by
    simp only [hClosedBallMembership, hY0Impl]
    exact ((continuousInProof_54 x).tendsto _).comp (hTendstoIdentity_8 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have hAtTopEqBy : ∀ t > 0, ∀ᶠ k in atTop, C.ballLog δ φ Y ≤ C.ballLog δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + ballDetIdentity Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) hIntegralNonnegIdentity_2)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have hLogEqLogExp : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := TendstoLocallyUniformlyOnIffForallTheory_2.tendstoGtBallLog hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, hBallMembership_10⟩ hconv r hr1
    have logHeightLeFinrank := hlim.eventually (Ioi_mem_nhds (by linarith : C.ballLog δ φ (fun z => Y (r * z)) - t / 4 <
      C.ballLog δ φ (fun z => Y (r * z))))
    filter_upwards [logHeightLeFinrank] with k hk
    have hAlgebraMapEqHb := abs_le.mp (hb x Y hOneSmulIdentity r hr1).2.2
    have hbkImpl := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [hLogEqLogExp] at hAlgebraMapEqHb hbkImpl
    have h1 : b * ballDetIdentity Y * s ≤ |b| * ballDetIdentity Y * s := mulBoundInProof_259 hIntegralNonnegIdentity_2 le_rfl hs0.le
    have h2 : b * ballDetIdentity (X k) * s ≤ |b| * |L| * s := mulBoundInProof_259 (hIntegralNonnegIdentity k) ((liminfInProof k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * ballDetIdentity Y * s := by rw [hK]; ring
    linarith [hAlgebraMapEqHb.1, hAlgebraMapEqHb.2, hbkImpl.1, hbkImpl.2]
  refine ⟨hOneSmulIdentity, fun θ hθ => ?_⟩
  have h1 := hTendstoEqBy_3.eventually (Iio_mem_nhds (by linarith : measurableEqCons (Y 0) (deriv Y 0) <
    measurableEqCons (Y 0) (deriv Y 0) + θ / 3))
  have h2 := hAtTopEqBy (θ / 3) (by positivity)
  have h3 := hAtTopEqBy_2 (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k hk1Impl hk2Impl hk3
  have h4 : ε * (ballDetIdentity Y - θ / (3 * ε)) ≤ ε * ballDetIdentity (X k) := mul_le_mul_of_nonneg_left hk3 hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold ConeSpaceToConeEqnData.mvPolynomialInProof_4
  linarith

end EventuallyLtOfLtLiminfAestronglyTheory

end Arithmetic.Hyperbolic
