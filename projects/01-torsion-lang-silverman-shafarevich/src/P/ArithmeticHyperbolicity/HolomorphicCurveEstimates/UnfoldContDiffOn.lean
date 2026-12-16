import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivContinuousLinearMap
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ValueEqZero2
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ContDiffGt

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

open IsLocalMaxOfDerivDerivNegCompLTheory StarDotProductMulVecCommStarDotTheory ContDiffOnProdImStarDotProductMulTheory

private theorem distBoundDetIdentity {k : ℕ} (M : Fin k → Fin k → ℂ) (l : Space k) :
    |distBound_4 (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold distBound_4
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem normLeDetIdentity {k : ℕ} (W : Space k) : ‖W‖ ^ 2 ≤ detIdentity W := by
  have h0 : 0 ≤ detIdentity W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (detIdentity W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (detIdentity W) ^ 2 := by gcongr
    _ = detIdentity W := Real.sq_sqrt h0

private theorem valuePos_138 {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, hminImpl⟩ := hK.exists_isMinOn hNeInProof hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hminImpl hx⟩

private theorem detIdentityLeCard_5 {N : ℕ} {S : Set (Space N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, detIdentity s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (contDiffGt (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem starEqDetIdentity {k : ℕ} (x : Space k) : star x ⬝ᵥ x = (detIdentity x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', detIdentity]
  push_cast
  rfl

private theorem analyticAtGtStar {k : ℕ} (w : Space k) {f : ℂ → Space k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : Space k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem hasDerivAtGtStar {k : ℕ} (w : Space k) {f : ℂ → Space k} {f' : Space k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def linearMapToContinuousLinearMap_2 {k : ℕ} (l : Space k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => distBound_4 (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [distBound_4]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [distBound_4, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem distBoundIdentity_27 {k : ℕ} (l : Space k) (M : Fin k → Fin k → ℂ) :
    linearMapToContinuousLinearMap_2 l M = distBound_4 (Matrix.of M) l := rfl

private theorem normBoundInProof_208 {k : ℕ} (l : Space k) :
    ‖linearMapToContinuousLinearMap_2 l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, distBoundIdentity_27]; exact distBoundDetIdentity M l

private theorem spaceNeContDiffAt (hL : SpaceContDiffAtCondition) {N R : ℕ} {c : Space N → Fin R → Fin R → ℂ}
    {S : Set (Space N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : Space N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : Space R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (distBound_4 (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, fderivInProof (fun y => Real.log (distBound_4 (Matrix.of (c y))⁻¹ l)) s W ≤ M * detIdentity W := by
  classical
  let U : Set (Space N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (contDiffOnGtMatrix hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let polynomialInProof_4 : Space N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ polynomialInProof_4 U := contDiffOnMatrix (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have hstrictPullback : ∀ y ∈ U, ContDiffAt ℝ ∞ polynomialInProof_4 y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have hD2Impl : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ polynomialInProof_4) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hD2Impl.mono hSU)
  have hcont : ContinuousOn (fun p : Space N × Space R => distBound_4 (Matrix.of (polynomialInProof_4 p.1)) p.2)
      (S ×ˢ sphere (0 : Space R) 1) := fun p hp =>
    (contDiffAtGtDistBound (n := 0) (((hstrictPullback p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmle⟩ := valuePos_138 (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    distBoundPos (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have hlowImpl : ∀ s ∈ S, ∀ l : Space R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ distBound_4 (Matrix.of (polynomialInProof_4 s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : Space R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := hmle (s, _) ⟨hs, hu⟩
    rw [hl', distBoundIdentity, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : Space N → ℝ := fun y => linearMapToContinuousLinearMap_2 l (polynomialInProof_4 y)
  have hDs : ContDiffAt ℝ 2 polynomialInProof_4 s := (hstrictPullback s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (linearMapToContinuousLinearMap_2 l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := distBoundPos (hpos s hs).inv hl
  have differentiableOnEqExp : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨differentiableOnEqExp.comp s hp2, fun W => ?_⟩
  have hform := hL.2.2.1 (Space N) Real.log p s W hp2 differentiableOnEqExp
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show fderivInProof (Real.log ∘ p) s W ≤ _
  rw [hform, Real.deriv_log, h2]
  have hlev : fderivInProof p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((fderivContinuousLinearMap (linearMapToContinuousLinearMap_2 l) hDs W).trans ?_)
    gcongr
    · exact normBoundInProof_208 l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have hLowIdentity_3 : m * ‖l‖ ^ 2 ≤ p s := hlowImpl s hs l hl
  have hW := normLeDetIdentity W
  have hneg : -((p s) ^ 2)⁻¹ * ‖endInProof_2 (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖endInProof_2 (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * fderivInProof p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine hlev.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have hM0Impl : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW hM0Impl]

private theorem derivLeFderiv_4 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) {N R : ℕ}
    {c : Space N → Fin R → Fin R → ℂ} {S : Set (Space N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : Space N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (wIdentity_2 : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → Space N) (η : ℂ → Space R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * measurableEqCons (X z) (deriv X z) ≤ fderivInProof (fun t => Real.log (distBound_4 (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, hM0Impl, hM⟩ := spaceNeContDiffAt hL hc hS h0 hpos
  obtain ⟨TrdegOverCondition, hCoeffIdentity_19, hMaxBound_2⟩ := detIdentityLeCard_5 hS
  refine ⟨M * TrdegOverCondition, mul_nonneg hM0Impl hCoeffIdentity_19, fun X η z hX hη hPowEqDivMulCancel ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < detIdentity (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (detIdentity (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (detIdentity (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (detIdentity (X z) : ℂ)
  have expInProof_152 : φ z = 1 := by simp only [φ, starEqDetIdentity]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (analyticAtGtStar _ hX).div analyticAt_const hnx
  let Y : ℂ → Space N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [expInProof_152]; exact one_ne_zero)).smul hX
  have hLtInProof_16 : Y z = a • X z := by simp only [Y, expInProof_152, div_one]
  have hHasDerivAtEqDifferentiableAt : HasDerivAt φ κ z := (hasDerivAtGtStar _ hX.differentiableAt.hasDerivAt).div_const _
  have factorialInProof_2 : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (hHasDerivAtEqDifferentiableAt.inv (by rw [expInProof_152]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [expInProof_152]; ring
  have differentiableOnBall_3 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (factorialInProof_2.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [expInProof_152, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have hDetIdentityIdentity_3 : detIdentity (deriv Y z) = detIdentity (a • X z) * measurableEqCons (X z) (deriv X z) := by
    rw [differentiableOnBall_3]; exact detIdentityIdentity_7 hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with matrixInProof_986
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with contDiffAtInProof_19
  set q₀ := distBound_4 C₀ (η z) with distBound_312
  have hq₀ : 0 < q₀ := distBoundPos hC₀ hPowEqDivMulCancel
  have hStarEqIsHermitian : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := starIdentity_16 hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := hStarEqIsHermitian
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have hDistBoundIdentity_4 : distBound_4 C₀⁻¹ ℓ = q₀ := distBoundIdentity_13 hC₀ _
  obtain ⟨hK2, hKle⟩ := hM s ha ℓ hℓ
  set K : Space N → ℝ := fun y => Real.log (distBound_4 (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → Space 1 := fun t _ => star ℓ ⬝ᵥ η t
  have hDetIdentityEqStar : ∀ t, detIdentity (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [detIdentity, L]
  have hAnalyticAtIdentity_28 : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := analyticAtGtStar _ hη
  have hAnalyticAtEqAnalyticAtConst : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => hAnalyticAtIdentity_28
  have hLz : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, hStarEqIsHermitian, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have hDetIdentityNePowNeZero : detIdentity (L z) ≠ 0 := by rw [hDetIdentityEqStar, hStarEqIsHermitian]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have hLe_52 : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have hOneIdentity_12 : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := hAnalyticAtEqAnalyticAtConst.contDiffAt.restrict_scalars ℝ
  have hcXImpl : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have hq2Impl := contDiffAtGtDistBound hcXImpl hLe_52
  have hDistLeO : distBound_4 (Matrix.of (c (X z))) (η z) = q₀ := by rw [distBound_312, matrixInProof_986, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (distBound_4 (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [hDistLeO]; exact hq₀.ne')).comp z hq2Impl
  have hContDiffAtIdentity_18 : ContDiffAt ℝ 2 (fun w : Space 1 => Real.log (detIdentity w)) (L z) :=
    (Real.contDiffAt_log.2 hDetIdentityNePowNeZero).comp _ contDiffGt.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (detIdentity (L t))) z := hContDiffAtIdentity_18.comp z hL2
  have hContDiffAtIdentity_8 : ContDiffAt ℝ 2 K (Y z) := by rw [hLtInProof_16]; exact hK2
  have hToCIdentity : ContDiffAt ℝ 2 (fun t => K (Y t)) z := hContDiffAtIdentity_8.comp z hOneIdentity_12
  have hFderivIdentity_18 : fderivInProof (fun t => Real.log (detIdentity (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (Space 1) (fun w => Real.log (detIdentity w)) L z 1 hContDiffAtIdentity_18 hAnalyticAtEqAnalyticAtConst
    rw [show (fun t => Real.log (detIdentity (L t))) = (fun w : Space 1 => Real.log (detIdentity w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) hLz).2 _).1, valueEqZero_767]
  have hFderivIdentity_11 : fderivInProof (fun t => K (Y t)) z 1 = fderivInProof K s (deriv Y z) := by
    have h := hL.2.1 ℂ (Space N) K Y z 1 hContDiffAtIdentity_8 hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, hLtInProof_16, fderiv_apply_one_eq_deriv]
  have hsub := fderivIdentity_7 hv₁ hToCIdentity 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    matrixPosDef_3 (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) wIdentity_2 hC₀
  have hTendstoIdentity_2 : Tendsto Y (𝓝 z) (𝓝 s) := hLtInProof_16 ▸ hY.continuousAt
  have hContinuousAtDistinct_2 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [expInProof_152]; exact one_ne_zero)
  have hFderivDistinct : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    hAnalyticAtIdentity_28.continuousAt.eventually_ne (by rw [hStarEqIsHermitian]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (detIdentity (L t)) - K (Y t) ≤
      Real.log (distBound_4 (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [hTendstoIdentity_2.eventually hPs, hContinuousAtDistinct_2, hFderivDistinct] with t hEvalGtElim hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have hContDiffAt_6 := starLeMul hEvalGtElim ℓ (η t)
    have hCoeffMemComap : 0 < distBound_4 (Matrix.of (c (Y t)))⁻¹ ℓ := distBoundPos hEvalGtElim.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, hDetIdentityEqStar, ← Real.log_div hn.ne' hCoeffMemComap.ne']
    exact Real.log_le_log (div_pos hn hCoeffMemComap) ((div_le_iff₀ hCoeffMemComap).2 hContDiffAt_6)
  have heq : Real.log (detIdentity (L z)) - K (Y z) = Real.log (distBound_4 (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [hDetIdentityEqStar, hStarEqIsHermitian, hLtInProof_16, ← matrixInProof_986, hDistBoundIdentity_4, hDistLeO, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := fderivBound_6 hu2 (hv₁.sub hToCIdentity) hle heq 1
  have hBallMembership_7 : 0 ≤ measurableEqCons (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have boundedDegree_140 : detIdentity s ≤ TrdegOverCondition := hMaxBound_2 s ha
  have hKW := hKle (deriv Y z)
  rw [hsub, hFderivIdentity_18, hFderivIdentity_11] at hcmp
  rw [hDetIdentityIdentity_3] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left boundedDegree_140 hM0Impl) hBallMembership_7]

theorem unfoldContDiffOn : ArithmeticHyperbolicCondition_38 := by
  unfold ArithmeticHyperbolicCondition_38 SpaceContDiffOnCondition
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, hPowEqLtTwoPowSelf⟩ := derivLeFderiv_4 (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη hPowEqDivMulCancel hBallMembership_5 => ?_⟩
  have hq : ∀ t, distBound_4 (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      distBound_4 (Matrix.of (c (X t))) (η t) := fun t => distBoundIdentity_15 _ _
  simpa only [hq] using hPowEqLtTwoPowSelf X η z hX hη hPowEqDivMulCancel hBallMembership_5

end Arithmetic.Hyperbolic
