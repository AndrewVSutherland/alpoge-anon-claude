import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space SpaceIsOpenCondition)

variable {n : ℕ}

private def spaceInProof_27 (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) (w : Space n) : Space n := fun i => isOfFinOrderInProof_8 i + (ρ i : ℂ) * w i

private lemma differentiableSpace_2 (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) : Differentiable ℂ (spaceInProof_27 isOfFinOrderInProof_8 ρ) := by
  unfold spaceInProof_27
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def spaceInProof_30 (isOfFinOrderInProof_8 : Space n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : Space n ≃ᵐ Space n where
  toFun := spaceInProof_27 isOfFinOrderInProof_8 ρ
  invFun z i := (z i - isOfFinOrderInProof_8 i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [spaceInProof_27]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [spaceInProof_27]
    field_simp
    ring
  measurable_toFun := (differentiableSpace_2 isOfFinOrderInProof_8 ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : Space n) (i : Fin n) => (z i - isOfFinOrderInProof_8 i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma volumeEqENNReal_15 (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma sigmaFiniteENNReal (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma volumeEqENNReal_18 (isOfFinOrderInProof_8 : Space n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (Space n)).map (spaceInProof_27 isOfFinOrderInProof_8 ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => isOfFinOrderInProof_8 i + (ρ i : ℂ) * z)) := fun i => by
    rw [volumeEqENNReal_15 _ (hρ i)]
    exact sigmaFiniteENNReal _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => isOfFinOrderInProof_8 i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    sigmaFiniteENNReal _
  simp only [volumeEqENNReal_15 _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (spaceInProof_27 isOfFinOrderInProof_8 ρ) = _
  rw [show spaceInProof_27 isOfFinOrderInProof_8 ρ = fun x i => isOfFinOrderInProof_8 i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma integralEqENNReal_4 (isOfFinOrderInProof_8 : Space n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : Space n → ℝ≥0∞) :
    ∫⁻ z in starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (spaceInProof_27 isOfFinOrderInProof_8 ρ w) := by
  have hLamBound_4 : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := spaceInProof_30 isOfFinOrderInProof_8 hLamBound_4
  have hprodImpl : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (Space n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : Space n → Space n) = spaceInProof_27 isOfFinOrderInProof_8 ρ from rfl, volumeEqENNReal_18 isOfFinOrderInProof_8 hLamBound_4, smul_smul, hprodImpl,
      one_smul]
  have hpre : e ⁻¹' starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, starRingEndEqPadicAlgCl, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖isOfFinOrderInProof_8 i + (ρ i : ℂ) * w i - isOfFinOrderInProof_8 i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma oneLeVolume : 1 ≤ volume (ball (0 : Space n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma differentiableGtMvPolynomial_6 (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem connectedMvPolynomial : ModelConditionCondition_73 := by
  intro differentiableAtGtTop sliceInProof_3 connected n isOfFinOrderInProof_8 ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have hValueNonneg_26 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) := by
    have : starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ = ⋂ i, (fun ζ : Space n => ‖ζ i - isOfFinOrderInProof_8 i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [starRingEndEqPadicAlgCl]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : Space n => MvPolynomial.eval ζ Δ := (differentiableGtMvPolynomial_6 Δ).continuous
  have hIsOpenEqUpperHalfPlane : IsOpen {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨hclImpl, mvPolynomialInProof_1019, -⟩ := connected n (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) Δ hopen hValueNonneg_26
  obtain ⟨g, hg, constantHImpl⟩ := sliceInProof_3 n (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (differentiableGtMvPolynomial_6 Δ).differentiableOn hclImpl hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have isPrimitiveRoot_16 : isOfFinOrderInProof_8 ∈ {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun hIsOpenEqUpperHalfPlane.measurableSet fun ζ hζ => by rw [← constantHImpl hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) mvPolynomialInProof_1019⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, integralEqENNReal_4 isOfFinOrderInProof_8 hρ]
  set G := fun w => g (spaceInProof_27 isOfFinOrderInProof_8 ρ w)
  have hmaps : MapsTo (spaceInProof_27 isOfFinOrderInProof_8 ρ) (ball 0 1) (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖isOfFinOrderInProof_8 i + (ρ i : ℂ) * w i - isOfFinOrderInProof_8 i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (differentiableSpace_2 isOfFinOrderInProof_8 ρ).differentiableOn hmaps
  have spanUniv_33 := ((differentiableAtGtTop n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have hG0Impl : G 0 = F isOfFinOrderInProof_8 := by
    have : spaceInProof_27 isOfFinOrderInProof_8 ρ 0 = isOfFinOrderInProof_8 := by
      funext i
      simp [spaceInProof_27]
    simp only [G, this]
    exact constantHImpl isPrimitiveRoot_16
  rw [hG0Impl] at spanUniv_33
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F isOfFinOrderInProof_8‖ ^ 2) = ENNReal.ofReal (‖F isOfFinOrderInProof_8‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F isOfFinOrderInProof_8‖ ^ 2) * volume (ball (0 : Space n) 1) := by gcongr; exact oneLeVolume
    _ ≤ _ := spanUniv_33

end Arithmetic.MilnorWood.CoversAndRothBounds
