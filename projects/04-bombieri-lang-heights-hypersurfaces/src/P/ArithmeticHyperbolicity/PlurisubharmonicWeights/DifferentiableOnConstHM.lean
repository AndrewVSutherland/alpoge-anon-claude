import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivEqZero
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.StarProjectionLeC
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivLeToReal

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Arithmetic.Hyperbolic

variable {n : ℕ}


private lemma fderivEqZero_26 (y v : Space n) : fderivInProof_2 (fun _ : Space n => (0 : ℂ)) y v = 0 := by
  simp [fderivInProof_2]

private lemma fderivIdentity_145 {θ θ' : Space n → ℂ} {y : Space n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : Space n) :
    fderivInProof_2 (fun z => θ z + θ' z) y v = fderivInProof_2 θ y v + fderivInProof_2 θ' y v := by
  have := fderiv_add h h'
  simp only [fderivInProof_2, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma fderivIdentity_141 (c : ℂ) {θ : Space n → ℂ} {y : Space n} (h : DifferentiableAt ℝ θ y)
    (v : Space n) : fderivInProof_2 (fun z => c * θ z) y v = c * fderivInProof_2 θ y v := by
  simp only [fderivInProof_2, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma continuousGtFderiv_7 {θ : Space n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : Space n) :
    Continuous fun y => fderivInProof_2 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma fderivEqZero_24 {θ : Space n → ℂ} {y : Space n} (hy : y ∉ tsupport θ) (v : Space n) :
    fderivInProof_2 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [fderivInProof_2, this]

private lemma memLpGtVolume {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u w : Space n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have hIntermediateFieldEqBy : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y hIntermediateFieldEqBy).continuousAt (mvPowerSeriesPderiv.mem_nhds hIntermediateFieldEqBy)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def expInProof_106 (φ ψ : Space n → ℝ) (y : Space n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma expPos_22 (φ ψ : Space n → ℝ) (y : Space n) : 0 < expInProof_106 φ ψ y := Real.exp_pos _

private lemma continuousOnExp {Ω : Set (Space n)} {φ ψ : Space n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (expInProof_106 φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def expConj (φ ψ : Space n → ℝ) (θ : Fin n → Space n → ℂ) (y : Space n) : ℂ :=
  (expInProof_106 φ ψ y : ℂ) * conj (∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j))

private lemma fderivEqZero_28 {θ : Fin n → Space n → ℂ} {y : Space n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j) = 0 :=
  Finset.sum_eq_zero fun j _ => fderivEqZero_24 (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma memLpExpConj {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {φ ψ : Space n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → Space n → ℂ} (hθ : ∀ j, ContDiffHasCompactSupportCondition Ω (θ j)) :
    MemLp (expConj φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have hKInclusion_2 : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => continuousGtFderiv_7 (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [fderivEqZero_28 h])) hKc
  exact memLpGtVolume mvPowerSeriesPderiv (continuous_ofReal.comp_continuousOn
    (continuousOnExp hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans hKInclusion_2)

private lemma spaceInProof_31 {Ω : Set (Space n)} : ContDiffHasCompactSupportCondition Ω (0 : Space n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma addGt_135 {Ω : Set (Space n)} {θ θ' : Space n → ℂ} (h : ContDiffHasCompactSupportCondition Ω θ) (h' : ContDiffHasCompactSupportCondition Ω θ') :
    ContDiffHasCompactSupportCondition Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma mulGt_82 {Ω : Set (Space n)} (c : ℂ) {θ : Space n → ℂ} (h : ContDiffHasCompactSupportCondition Ω θ) :
    ContDiffHasCompactSupportCondition Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma expConjIdentity_2 (φ ψ : Space n → ℝ) {θ θ' : Fin n → Space n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : Space n) :
    expConj φ ψ (fun j z => θ j z + θ' j z) y = expConj φ ψ θ y + expConj φ ψ θ' y := by
  simp only [expConj, fderivIdentity_145 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma expConjIdentity_3 (φ ψ : Space n → ℝ) (c : ℂ) {θ : Fin n → Space n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : Space n) :
    expConj φ ψ (fun j z => conj c * θ j z) y = c * expConj φ ψ θ y := by
  simp only [expConj, fderivIdentity_141 _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma continuousGtMul {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u w : Space n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have hIntermediateFieldEqBy : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y hIntermediateFieldEqBy).continuousAt (mvPowerSeriesPderiv.mem_nhds hIntermediateFieldEqBy)).mul hw.continuousAt

private lemma integralEqNorm {Ω : Set (Space n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma tsupportInclusion {θ : Space n → ℂ} (v : Space n) :
    tsupport (fun y => fderivInProof_2 θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (fderivEqZero_24 h v)) (isClosed_tsupport _)

private lemma integrableGtMul {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u θ : Space n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : ContDiffHasCompactSupportCondition Ω θ) (v : Space n) : Integrable fun y => u y * fderivInProof_2 θ y v :=
  (continuousGtMul mvPowerSeriesPderiv hu (continuousGtFderiv_7 hθ.1 v) ((tsupportInclusion v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => fderivInProof_2 θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupportInclusion v)).mul_left

theorem differentiableOnConstHM : ArithmeticHyperbolicCondition_40 := by
  intro _ hW tsupportInProof n Ω g F φ₀ φ ψ mvPowerSeriesPderiv hD hφ hψ hBallMembership_4 hη hg hf
  obtain ⟨η, b, algebraMapInProof_172, hIccMembership_2, fderivInProof_23⟩ := hη
  by_cases hM : eNNRealLeMetric Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : eNNRealLeMetric Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have measurableSetInProof_36 : MeasurableSet Ω := mvPowerSeriesPderiv.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have finsuppSingle_55 : ContinuousOn ψ Ω := hψ.continuousOn
  have hgcImpl : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (expInProof_106 φ ψ) Ω := continuousOnExp hφc finsuppSingle_55
  have finrankInProof_23 : ∀ y, ((expInProof_106 φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [expInProof_106, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hContinuousEqContinuousCircleMap : ContinuousOn (fun y => (expInProof_106 φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (expPos_22 φ ψ y).ne'
  have hNormIdentity_10 : ∀ y, ‖(expInProof_106 φ ψ y : ℂ)⁻¹‖ = (expInProof_106 φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expPos_22 φ ψ y)]
  have monicInProof_33 : MemLp (fun y => g y * (expInProof_106 φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (expInProof_106 φ ψ y : ℂ)⁻¹) Ω := hgcImpl.mul hContinuousEqContinuousCircleMap
    have hmeas : AEStronglyMeasurable (fun y => g y * (expInProof_106 φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable measurableSetInProof_36
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (expInProof_106 φ ψ y : ℂ)⁻¹‖ ^ 2) =
        eNNRealLeMetric Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold eNNRealLeMetric
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, hNormIdentity_10, finrankInProof_23]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := monicInProof_33.toLp _ with hG
  have hRangeNotMem : ∀ θ : Fin n → Space n → ℂ, (∀ j, ContDiffHasCompactSupportCondition Ω (θ j)) → MemLp (expConj φ ψ θ) 2 μ :=
    fun θ hθ => memLpExpConj mvPowerSeriesPderiv hφc finsuppSingle_55 hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → Space n → ℂ, ∃ hθ : ∀ j, ContDiffHasCompactSupportCondition Ω (θ j), x = (hRangeNotMem θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', hIcoMembership, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => addGt_135 (hθ j) (hIcoMembership j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (expConjIdentity_2 φ ψ (fun j => (hθ j).1) (fun j => (hIcoMembership j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => spaceInProof_31, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [expConj, show (0 : Space n → ℂ) = fun _ => 0 from rfl, fderivEqZero_26])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => mulGt_82 _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (expConjIdentity_3 φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have hkeyImpl : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (eNNRealLeMetric Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(hRangeNotMem θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((hRangeNotMem θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (hRangeNotMem θ hθ), MemLp.coeFn_toLp monicInProof_33] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', expConj, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (expInProof_106 φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (expPos_22 φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j) :=
            integral_finsetSum _ fun j _ => (integrableGtMul mvPowerSeriesPderiv hgcImpl (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [fderivEqZero_24 (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              TsupportFderivApplySubsetTsupportTheory.fderivIdentity_55 mvPowerSeriesPderiv hgd (hθ j) _
    have hnorm : ‖((hRangeNotMem θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, fderivInProof_2 (θ j) y (tendstoGtAtTop_3 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← integralEqNorm]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hRangeNotMem θ hθ)] with y h1
      rw [h1, expConj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expPos_22 φ ψ y),
        Complex.norm_conj, mul_pow, expInProof_106, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact ContinuousOfLpLintegralMulLeLpMulTheory.fderivLeToReal hW mvPowerSeriesPderiv hD hφ hψ hBallMembership_4 η b algebraMapInProof_172 hIccMembership_2 fderivInProof_23 hf hM' θ hθ
  set hL := Vᗮ.starProjection G with hLogEqMulNonneg_2
  have hStarProjectionApplyMemIdentity : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (eNNRealLeMetric Ω F (φ - 2 • ψ)).toReal :=
    InnerLeftOfMemOrthogonalOrthogonalTheory.starProjectionLeC V G _ (by positivity) hkeyImpl
  have fderivInProof_21 : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j, ∫ y in Ω, (expInProof_106 φ ψ y : ℂ) * hL y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, ContDiffHasCompactSupportCondition Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact spaceInProof_31
    have hsum : ∀ y, ∑ i, fderivInProof_2 (if i = j then θ else 0) y (tendstoGtAtTop_3 i) = fderivInProof_2 θ y (tendstoGtAtTop_3 j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : Space n → ℂ) = fun _ => 0 from rfl, fderivEqZero_26]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 hStarProjectionApplyMemIdentity _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hRangeNotMem _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', expConj, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (expInProof_106 φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) mvPowerSeriesPderiv.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := tsupportInProof n Ω _ mvPowerSeriesPderiv hloc fderivInProof_21
  refine ⟨h, hdiff, ?_⟩
  have hfin : eNNRealLeMetric Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← integralEqNorm, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold eNNRealLeMetric
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp monicInProof_33] with y h1 h2 h3
    have hc : (expInProof_106 φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (expPos_22 φ ψ y).ne'
    have hMulIdentity_27 : hL y = h y * (expInProof_106 φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have h3Impl : G y = g y * (expInProof_106 φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [h3Impl, hMulIdentity_27, ← sub_mul, norm_mul, mul_pow, hNormIdentity_10, finrankInProof_23]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (eNNRealLeMetric Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * eNNRealLeMetric Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end Arithmetic.Hyperbolic
