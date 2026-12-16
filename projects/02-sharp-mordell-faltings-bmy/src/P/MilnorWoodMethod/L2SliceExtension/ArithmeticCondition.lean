import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace arithmeticCondition_138

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic (Space endInProof_2 fderivInProof_2 tendstoGtAtTop_3)

variable {n : ℕ}

theorem addIdentity_182 (v a a' : Space n) : evalEqZero v (a + a') = evalEqZero v a + evalEqZero v a' := by
  simp [evalEqZero, mul_add, Finset.sum_add_distrib]

theorem conjIdentity_15 (v a : Space n) (c : ℂ) : evalEqZero v (c • a) = conj c * evalEqZero v a := by
  simp only [evalEqZero, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem valueEqZero_1225 (v : Space n) : evalEqZero v 0 = 0 := by simp [evalEqZero]

theorem conjIdentity_24 (v : Space n) (c : ℂ) (j : Fin n) : evalEqZero v (c • tendstoGtAtTop_3 j) = v j * conj c := by
  rw [conjIdentity_15]
  simp [evalEqZero, tendstoGtAtTop_3, Pi.single_apply, mul_comm]

theorem fderivEqEq {f g : Space n → ℂ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (z : Space n) :
    endInProof_2 f y z = endInProof_2 g y z := by
  simp only [Hyperbolic.endInProof_2, h.fderiv_eq]

theorem valueEqZero_489 (f : Space n → Space n) (y : Space n) (h : f =ᶠ[𝓝 y] 0) :
    arithmeticInProof_130 f y = 0 := by
  unfold arithmeticInProof_130
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [fderivEqEq hk]
  simp [Hyperbolic.endInProof_2]

theorem conjIdentity_19 (F : CoordsSpaceFderivMemLpData) (f : Space n → Space n) (θ : Space n → ℂ) (j : Fin n)
    (y : Space n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • tendstoGtAtTop_3 j) :
    arithmeticInProof_130 f y = conj (fderivInProof_2 θ y (tendstoGtAtTop_3 j)) := by
  unfold arithmeticInProof_130
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, tendstoGtAtTop_3]
    rw [fderivEqEq hj]
    exact (F.star n θ y (tendstoGtAtTop_3 j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, tendstoGtAtTop_3, hk]
    rw [fderivEqEq hk']
    simp [Hyperbolic.endInProof_2]
  · simp

end arithmeticCondition_138

namespace arithmeticCondition_138

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic (Space endInProof_2 fderivInProof_2 tendstoGtAtTop_3)

theorem rangeEqIdeal : ArithmeticCondition_467 := by
  intro matrixInProof_23 hMap_65 n Y _ _ C w v M hC hw hPosIffNeZeroIdentity hvImpl hM hest
  have G : C.RestrictIsOpenBaseSecData := matrixInProof_23.germ n Y C hC
  have ModelElimCondition : C.FiniteIsCompactBaseSecData := matrixInProof_23.mass n Y C hC
  have subringInProof_4 : C.SubgroupCoreConditionCondition := matrixInProof_23.form n Y C hC
  have hcoordEach : CoordsSpaceFderivMemLpData := matrixInProof_23.first
  have := hC.borel
  have hvc : ContinuousOn v C.mvPolynomialEqAdjoin := (G.smooth (Space n) v hvImpl).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.mvPolynomialEqAdjoin :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → Space n) :=
    { carrier := {a | C.SmoothImpl a ∧ ∃ K, C.IsCompactBaseCondition K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(subringInProof_4.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : Space n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(subringInProof_4.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have hToSubringIff : ∀ a : S, C.SmoothImpl (a : Y → Space n) ∧ ∃ K, C.IsCompactBaseCondition K (a : Y → Space n) :=
    fun a => a.2
  have pairInProof_27 : ∀ a : S, Integrable (fun x => evalEqZero (v x) ((a : Y → Space n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := hToSubringIff a
    have hac : ContinuousOn (a : Y → Space n) C.mvPolynomialEqAdjoin := (G.smooth (Space n) _ ha).1
    have hc : ContinuousOn (fun x => evalEqZero (v x) ((a : Y → Space n) x)) C.mvPolynomialEqAdjoin := by
      unfold evalEqZero
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have hcar : C.IsCompactBaseCondition K (fun x => evalEqZero (v x) ((a : Y → Space n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, valueEqZero_1225]⟩
    exact memLp_one_iff_integrable.1 ((ModelElimCondition.cont ℂ _ hc).2.1 K 1 hcar)
  let D : S → Y → ℂ := fun a x => C.natDegreeBound (a : Y → Space n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := hToSubringIff a
    obtain ⟨hs, -, hcKImpl⟩ := subringInProof_4.natDegreeBound _ ha
    have hc : ContinuousOn (D a) C.mvPolynomialEqAdjoin := (G.smooth ℂ _ hs).1.mul hsq
    have hcar : C.IsCompactBaseCondition K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (hcKImpl K hK).2.2 x hx hxK]⟩
    exact (ModelElimCondition.cont ℂ _ hc).2.1 K 2 hcar
  have haddImpl : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [ModelElimCondition.hXMembership] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((subringInProof_4.linear _ _ 1 (hToSubringIff a).1 (hToSubringIff a').1).2.2 x hx).1]
    ring
  have hsmulImpl : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [ModelElimCondition.hXMembership] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((subringInProof_4.linear _ _ c (hToSubringIff a).1 (hToSubringIff a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, evalEqZero (v x) ((a : Y → Space n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, addIdentity_182]
        rw [integral_add (pairInProof_27 a) (pairInProof_27 a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, conjIdentity_15, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := hToSubringIff a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.natDegreeBound (a : Y → Space n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [ModelElimCondition.hXMembership] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hPosIffNeZeroIdentity x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, hh2Impl, hHDvdM, hΛ⟩ := hMap_65 Y S C.μ D Λ M hM hD haddImpl hsmulImpl hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hh2Impl.aestronglyMeasurable).mul
      (ModelElimCondition.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := hh2Impl.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ModelElimCondition.hXMembership] with x hx
          have hx0 := hPosIffNeZeroIdentity x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hHDvdM
  intro O σ hσ
  have submoduleInProof_682 : MeasurableSet O := hσ.1.measurableSet
  have himgImpl : IsOpen (σ '' O) := (G.fderivIdentity_2 O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, hIsIntegralEqPolynomial⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have hBSubsetO : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans hIsIntegralEqPolynomial
    have hclB : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (hIsIntegralEqPolynomial.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have hPowLeMul_2 : C.IsOpenDifferentiableOnCondition (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, hBSubsetO.trans hσ.2.1, hσ.2.2.1.mono hBSubsetO, fun z hz => hσ.2.2.2 z (hBSubsetO hz)⟩
    obtain ⟨b, hb⟩ := ((ModelElimCondition.cont ℂ _ hsq).2.2 _ isOpen_ball hBc hclB).1
    have hpmImpl : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (hh2Impl.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem hpmImpl] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (hBSubsetO hz)]
      exact hz
    have hu' := ((ModelElimCondition.fderivIdentity_2 ℂ _ σ _ hPowLeMul_2).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, hPolynomialEqZero_3, hAlgebraMapEqMemInsertSelf⟩ := hθ
    let θ' : Space n → Space n := fun z => conj (θ z) • tendstoGtAtTop_3 j
    have hContDiffEqConjCLE : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨hSBound_15, hConj_19, hConj_18⟩ :=
      G.lift (Space n) O σ θ' hσ hContDiffEqConjCLE (hPolynomialEqZero_3.mono hsupp) ((closure_mono hsupp).trans hAlgebraMapEqMemInsertSelf)
    have hmem : C.lift O σ θ' ∈ S := ⟨hSBound_15, tsupport θ', hConj_19⟩
    have hpa : ∀ x, evalEqZero (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [MvPolynomialSubmoduleSubgroupData.lift, hx, θ', conjIdentity_24]
      · simp [MvPolynomialSubmoduleSubgroupData.lift, hx, valueEqZero_1225]
    have hL : ∫ x, evalEqZero (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator himgImpl.measurableSet,
        (ModelElimCondition.fderivIdentity_2 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun submoduleInProof_682 fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (fderivInProof_2 θ ξ (tendstoGtAtTop_3 j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (fderivInProof_2 θ (C.p x) (tendstoGtAtTop_3 j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [ModelElimCondition.hXMembership] with x hx
        by_cases hxO : x ∈ σ '' O
        · rw [indicator_of_mem hxO]
          simp only [D, MvPolynomialSubmoduleSubgroupData.natDegreeBound]
          rw [conjIdentity_19 hcoordEach _ θ j _ ((hConj_18 x hx).1 hxO)]
        · rw [indicator_of_notMem hxO]
          simp only [D, MvPolynomialSubmoduleSubgroupData.natDegreeBound]
          rw [valueEqZero_489 _ _ ((hConj_18 x hx).2 hxO)]
          ring
      rw [integral_congr_ae hae, integral_indicator himgImpl.measurableSet, (ModelElimCondition.fderivIdentity_2 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun submoduleInProof_682 fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have hAnalyticAtEqBy := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at hAnalyticAtEqBy
    rw [hL, hR] at hAnalyticAtEqBy
    have hc := congrArg conj hAnalyticAtEqBy
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end arithmeticCondition_138

theorem arithmeticCondition_138 : ArithmeticCondition_467 := by
  exact arithmeticCondition_138.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
