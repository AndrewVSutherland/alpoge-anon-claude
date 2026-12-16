import P.MilnorWoodMethod.BoundedCocycles.BirationalData
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.Order

private theorem continuousIdentity_12 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} {Ω : Set X} (hπ : IsCoveringMapOn π Ω) {x : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hx : ContinuousOn x (Icc 0 l)) (icc_27 : ∀ θ ∈ Icc 0 l, x θ ∈ Ω) (z₀ : Z) (hz₀ : π z₀ = x 0) :
    ∃ γ : ℝ → Z, Continuous γ ∧ ∀ θ ∈ Icc 0 l, π (γ θ) = x θ := by
  have hmem : ∀ t : unitInterval, l * (t : ℝ) ∈ Icc 0 l := fun t =>
    ⟨mul_nonneg hl.le t.2.1, mul_le_of_le_one_right hl.le t.2.2⟩
  let γ₁ : C(unitInterval, Ω) :=
    ⟨fun t => ⟨x (l * t), icc_27 _ (hmem t)⟩,
      ((hx.comp_continuous (continuous_const.mul continuous_subtype_val) hmem).subtype_mk _)⟩
  have hz : π z₀ ∈ Ω := hz₀ ▸ icc_27 0 ⟨le_rfl, hl.le⟩
  obtain ⟨Γ, hΓ, -⟩ := hπ.isCoveringMap_restrictPreimage.exists_path_lifts γ₁ ⟨z₀, hz⟩
    (Subtype.ext (by simp [γ₁, hz₀]))
  refine ⟨fun θ => (Γ (projIcc 0 1 zero_le_one (θ / l))).1, continuous_subtype_val.comp
    (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const l))), ?_⟩
  intro θ hθ
  have h2 : θ / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hl.le, (div_le_one hl).2 hθ.2⟩
  have h1 := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (θ / l)))
  simp only [Function.comp_apply, Set.restrictPreimage, γ₁, ContinuousMap.coe_mk,
    projIcc_of_mem _ h2, MapsTo.val_restrict_apply] at h1
  show π (Γ (projIcc 0 1 zero_le_one (θ / l))).1 = x θ
  rw [projIcc_of_mem _ h2, h1, mul_div_cancel₀ θ hl.ne']

theorem htraceHconn : ModelConditionCondition_44 := by
  intro _ coreInProof_95 htrace X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxC hxl hm
  obtain ⟨ha, hμ, -⟩ := htrace X Z G T C π c w μ a u hC hπ hconn
  obtain ⟨-, -, -, hDerivInProof_12, hDerivInProof_14⟩ := coreInProof_95 X Z G C π hC hπ
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.le, le_rfl⟩
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hxC 0 h0).1
  obtain ⟨γ, hγ, hγx⟩ :=
    continuousIdentity_12 hπ.covering hl hx (fun θ hθ => (hxC θ hθ).1) z₀ hz₀
  have hValueNonneg_24 : π (γ 0) ∈ C.Ω := (hγx 0 h0).symm ▸ (hxC 0 h0).1
  obtain ⟨g, hg, -⟩ := hπ.trans (γ 0) (γ l) hValueNonneg_24 (by rw [hγx l hlm, hγx 0 h0, hxl])
  obtain ⟨b, hb⟩ := hm γ hγ.continuousOn hγx g hg.symm
  set h : ℝ → ℝ := fun θ => u (γ θ) b with hh
  have hend : h l - h 0 = -m := by
    have hgzImpl : π (g • γ 0) ∈ C.Ω := (hπ.inv g (γ 0)).symm ▸ hValueNonneg_24
    have e1 := hconn.shift (g • γ 0) b (g • b) m hgzImpl hb
    have e2 := hconn.inv g (γ 0) b hValueNonneg_24
    simp only [hh, ← hg]
    linarith
  have hloc : ∀ realInProof_3 ∈ Icc 0 l, ∃ φ : ℂ → ℝ, (∀ᶠ θ in 𝓝[Icc 0 l] realInProof_3, h θ = φ (η θ)) ∧
      DifferentiableAt ℝ φ (η realInProof_3) ∧ ‖a (x realInProof_3) + fderiv ℝ φ (η realInProof_3)‖ ^ 2 ≤ μ (x realInProof_3) := by
    intro realInProof_3 hθ₀
    have hz : π (γ realInProof_3) ∈ C.Ω := (hγx realInProof_3 hθ₀).symm ▸ (hxC realInProof_3 hθ₀).1
    have hp : ∀ θ ∈ Icc 0 l, C.p (π (γ θ)) 0 = η θ := fun θ hθ => by
      rw [hγx θ hθ]; exact (hxC θ hθ).2
    obtain ⟨O, τ, hτ, hO, hSubgroupIdentity⟩ := hDerivInProof_12 (γ realInProof_3) hz
    rw [hp realInProof_3 hθ₀] at hO hSubgroupIdentity
    have logHeightLeFinrank := ((hDerivInProof_14 O τ hτ).2.1 (η realInProof_3) hO).1
    rw [hSubgroupIdentity] at logHeightLeFinrank
    have ht : Tendsto γ (𝓝[Icc 0 l] realInProof_3) (𝓝[π ⁻¹' C.Ω] (γ realInProof_3)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun θ hθ => show π (γ θ) ∈ C.Ω from
          (hγx θ hθ).symm ▸ (hxC θ hθ).1⟩
    obtain ⟨-, -, hu1, hbound⟩ := hconn.leaf O τ hτ
    refine ⟨fun t => u (τ t) b, ?_, ((hu1 b).differentiableOn one_ne_zero (η realInProof_3) hO).differentiableAt
      (hτ.1.mem_nhds hO), ?_⟩
    · filter_upwards [ht.eventually logHeightLeFinrank, self_mem_nhdsWithin] with θ e hθ
      rw [hp θ hθ] at e
      simp only [hh, e]
    · have := (hbound (η realInProof_3) hO).2.2 b
      rwa [hSubgroupIdentity, hγx realInProof_3 hθ₀] at this
  have hOneBound_22 : Differentiable ℝ η := hη.differentiable one_ne_zero
  have existsCongr : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hIccEqIco : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hcont : ContinuousOn h (Icc 0 l) := fun realInProof_3 hθ₀ => by
    obtain ⟨φ, logHeightLeFinrank, hφ, -⟩ := hloc realInProof_3 hθ₀
    exact (hφ.continuousAt.comp hOneBound_22.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq
      logHeightLeFinrank (logHeightLeFinrank.self_of_nhdsWithin hθ₀)
  have hderiv : ∀ realInProof_3 ∈ Ioo 0 l, HasDerivAt h (deriv h realInProof_3) realInProof_3 ∧
      |a (x realInProof_3) (deriv η realInProof_3) + deriv h realInProof_3| ≤ √(μ (x realInProof_3)) * ‖deriv η realInProof_3‖ := by
    intro realInProof_3 hθ₀
    obtain ⟨φ, logHeightLeFinrank, hφ, hb⟩ := hloc realInProof_3 (Ioo_subset_Icc_self hθ₀)
    have hMvPolynomialIdentity_3 : h =ᶠ[𝓝 realInProof_3] φ ∘ η := by
      rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hθ₀.1 hθ₀.2)] at logHeightLeFinrank
    have hd : HasDerivAt h (fderiv ℝ φ (η realInProof_3) (deriv η realInProof_3)) realInProof_3 :=
      (hφ.hasFDerivAt.comp_hasDerivAt realInProof_3 (hOneBound_22 realInProof_3).hasDerivAt).congr_of_eventuallyEq hMvPolynomialIdentity_3
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have hn : ‖a (x realInProof_3) + fderiv ℝ φ (η realInProof_3)‖ ≤ √(μ (x realInProof_3)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hb
    calc |a (x realInProof_3) (deriv η realInProof_3) + fderiv ℝ φ (η realInProof_3) (deriv η realInProof_3)|
        = ‖(a (x realInProof_3) + fderiv ℝ φ (η realInProof_3)) (deriv η realInProof_3)‖ := by
          rw [Real.norm_eq_abs, add_apply]
      _ ≤ ‖a (x realInProof_3) + fderiv ℝ φ (η realInProof_3)‖ * ‖deriv η realInProof_3‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ √(μ (x realInProof_3)) * ‖deriv η realInProof_3‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hmaps : MapsTo x (Icc 0 l) C.Ω := fun θ hθ => (hxC θ hθ).1
  have hasCompactSupportInProof_5 : ContinuousOn (fun θ => a (x θ) (deriv η θ)) (Icc 0 l) :=
    (ha.comp hx hmaps).clm_apply existsCongr.continuousOn
  have hBc : ContinuousOn (fun θ => √(μ (x θ)) * ‖deriv η θ‖) (Icc 0 l) :=
    (hμ.comp hx hmaps).sqrt.mul (continuous_norm.comp existsCongr).continuousOn
  have hA : IntervalIntegrable (fun θ => a (x θ) (deriv η θ)) volume 0 l :=
    (hIccEqIco ▸ hasCompactSupportInProof_5).intervalIntegrable
  have hB : IntervalIntegrable (fun θ => √(μ (x θ)) * ‖deriv η θ‖) volume 0 l :=
    (hIccEqIco ▸ hBc).intervalIntegrable
  obtain ⟨MA, hCoeffEqMulPos⟩ := isCompact_Icc.exists_bound_of_continuousOn hasCompactSupportInProof_5
  obtain ⟨MBImpl, extInProof_2⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hD : IntervalIntegrable (deriv h) volume 0 l := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2
      (IntegrableOn.of_bound measure_Ioo_lt_top (stronglyMeasurable_deriv h).aestronglyMeasurable
        (MBImpl + MA) (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_))
    have e1 := (hderiv θ hθ).2
    have e2 := hCoeffEqMulPos θ (Ioo_subset_Icc_self hθ)
    have e3Impl := extInProof_2 θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_eq_abs] at e2 e3Impl ⊢
    have e4 := le_abs_self (√(μ (x θ)) * ‖deriv η θ‖)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hftc : ∫ θ in (0 : ℝ)..l, deriv h θ = h l - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hcont
      (fun θ hθ => (hderiv θ hθ).1) hD
  have hsum : (∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m =
      ∫ θ in (0 : ℝ)..l, (a (x θ) (deriv η θ) + deriv h θ) := by
    rw [intervalIntegral.integral_add hA hD, hftc, hend, sub_eq_add_neg]
  rw [hsum]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hA.add hD).abs hB
    fun θ hθ => (hderiv θ hθ).2

end Arithmetic.MilnorWood.Order
