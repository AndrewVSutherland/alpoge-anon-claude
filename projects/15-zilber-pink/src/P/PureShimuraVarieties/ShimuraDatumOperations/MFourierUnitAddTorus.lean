import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.IntegralShimuraModels.FrobeniusCongruences.MatCan
import P.PureShimuraVarieties.ShimuraDatumOperations.UX
import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.EventuallyNhdsWithinOfEventuallyTheory
open Filter Topology Complex Set
section
open MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

theorem mFourierIdentity_5 (k : d → ℤ) (x y : UnitAddTorus d) : mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp [mFourier, fourier_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]
theorem supportLeCard (H : AddSubgroup (UnitAddTorus d)) (c : IsClosed (H : Set (UnitAddTorus d)))
    (h : ∀ k : d → ℤ, (∀ x ∈ H, mFourier k x = 1) → k = 0) (a : UnitAddTorus d) : a ∈ H := by_contra fun n => by
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  borelize (↥H)
  let μ : Measure H := Measure.addHaarMeasure ⊤
  have μ1 : μ univ = 1 := Measure.addHaarMeasure_self
  have : IsProbabilityMeasure μ := ⟨μ1⟩
  have it : ∀ (b : UnitAddTorus d) (g : C(UnitAddTorus d, ℂ)), Integrable (fun x : H => g (b + x)) μ := fun b g =>
    (show Continuous fun x : H => g (b + x) by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Λ : UnitAddTorus d → C(UnitAddTorus d, ℂ) →L[ℂ] ℂ := fun b => LinearMap.mkContinuous
    ⟨⟨fun g => ∫ x : H, g (b + x) ∂μ, fun g g' => integral_add (it b g) (it b g')⟩, fun s g => integral_const_mul s _⟩ 1 fun g => by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun x : H => g.norm_coe_le_norm (b + x))
  have l1 : ∀ b k, Λ b (mFourier k) = mFourier k b * Λ 0 (mFourier k) := fun b k =>
    (integral_congr_ae (.of_forall fun x => by simp only [mFourierIdentity_5 k b, zero_add])).trans (integral_const_mul _ _)
  have e : Λ a = Λ 0 := ContinuousLinearMap.ext_on (s := range (mFourier (d := d)))
    (Submodule.dense_iff_topologicalClosure_eq_top.2 span_mFourier_closure_eq_top) (by
      rintro _ ⟨k, rfl⟩
      by_cases z : k = 0
      · rw [l1, z, mFourier_zero, ContinuousMap.one_apply, one_mul]
      · obtain ⟨x, m⟩ := not_forall.1 (mt (h k) z)
        obtain ⟨m, q⟩ := Classical.not_imp.1 m
        have : Λ x (mFourier k) = Λ 0 (mFourier k) := (integral_add_left_eq_self (fun y : H => mFourier k y) ⟨x, m⟩).trans
          (integral_congr_ae (.of_forall fun y => by simp only [zero_add]))
        rw [l1] at this
        rw [l1, by_contra fun w => q ((mul_eq_right₀ w).1 this), mul_zero])
  obtain ⟨g, g0Impl, g1, -⟩ := exists_continuous_zero_one_of_isClosed c (c.preimage (continuous_sub_right a))
    (disjoint_left.2 fun x m m' => n (by simpa using H.sub_mem m m'))
  have := congrArg (· ⟨fun x => (g x : ℂ), by fun_prop⟩) e
  have a1 : ∀ x : H, g (a + x) = 1 := fun x => g1 (by simp)
  have a0 : ∀ x : H, g x = 0 := fun x => g0Impl x.2
  simp [Λ, a1, a0] at this

def E (a : UnitAddTorus d) : d → ℂ := fun j => fourier 1 (a j)
omit [Fintype d] in
theorem addEqPow_12 (a b : UnitAddTorus d) : E (a + b) = E a * E b := funext fun j => by
  simp [E, AddCircle.toCircle_add]
theorem mFourierEqProd (k : d → ℤ) (a : UnitAddTorus d) : mFourier k a = ∏ j, E a j ^ k j := by
  simp [mFourier, E, fourier_apply, AddCircle.toCircle_zsmul]
omit [Fintype d] in
theorem unitAddCircleEqExp (t : d → ℝ) : E (fun j => ((t j / (2 * Real.pi) : ℝ) : UnitAddCircle)) = fun j => exp (t j * I) := funext fun j => by
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [E, fourier_coe_apply]; congr 1; push_cast; field_simp

theorem finitePlaceLeOne {Ω : Set (d → ℂ)} (valuationLePow : Bornology.IsBounded Ω) {l u : d → ℂ} (m : MapsTo (l * ·) Ω Ω) (h : u ∈ Ω) {j : d} (n : u j ≠ 0) :
    ‖l j‖ ≤ 1 := le_of_not_gt fun q => by
  obtain ⟨C, hC⟩ := valuationLePow.exists_norm_le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖u j‖) q
  have : l ^ k * u ∈ Ω := by
    clear hk
    induction k with
    | zero => simpa using h
    | succ k i => rw [pow_succ', mul_assoc]; exact m i
  have := (norm_le_pi_norm _ j).trans (hC _ this)
  rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow] at this
  exact this.not_gt ((div_lt_iff₀ (norm_pos_iff.2 n)).1 hk)

theorem sMemEval {Ω Z : Set (d → ℂ)} {F : (d → ℂ) → ℂ} (l : d → d → ℂ) (o : IsOpen Ω) (ofRealIdentity : Convex ℝ Ω) (valuationLePow : Bornology.IsBounded Ω)
    (z : 0 ∈ Ω) (analyticAtGtPolynomial : AnalyticOnNhd ℂ F Ω) (m : ∀ σ, (l σ * ·) '' Ω = Ω) (ind : ∀ k : d → ℤ, (∀ σ, ∏ j, l σ j ^ k j = 1) → k = 0)
    (hZImpl : ∀ σ, MapsTo (l σ * ·) Z Z) (pairIdentity : ∀ x ∈ Z, F x = 0) {u : d → ℂ} (hUMemZ : u ∈ Z) (h : u ∈ Ω) (n : ∀ j, u j ≠ 0) :
    ∀ x ∈ Ω, F x = 0 := by
  have m1 : ∀ σ, MapsTo (l σ * ·) Ω Ω := fun σ x k => (m σ).le ⟨x, k, rfl⟩
  have analyticAtInProof : ∀ σ j, l σ j ≠ 0 := fun σ j => let ⟨x, _, e⟩ := (m σ).ge h; left_ne_zero_of_mul ((congrFun e j).trans_ne (n j))
  have l1 : ∀ σ j, ‖l σ j‖ = 1 := fun σ j => (finitePlaceLeOne valuationLePow (m1 σ) h (n j)).antisymm (by
    have := finitePlaceLeOne valuationLePow (l := (l σ)⁻¹) (fun x k => by
      obtain ⟨y, p, rfl⟩ := (m σ).ge k
      exact mem_of_eq_of_mem (funext fun j => inv_mul_cancel_left₀ (analyticAtInProof σ j) _) p) h (n j)
    rwa [Pi.inv_apply, norm_inv, inv_le_one₀ (norm_pos_iff.2 (analyticAtInProof σ j))] at this)
  obtain ⟨a, ha⟩ : ∃ a : d → UnitAddTorus d, ∀ σ, E (a σ) = l σ := ⟨_, fun σ => (unitAddCircleEqExp fun j => arg (l σ j)).trans (funext fun j => by
    simpa [l1] using norm_mul_exp_arg_mul_I (l σ j))⟩
  have totalDegreeIffEval : Dense (AddSubmonoid.closure (range a) : Set (UnitAddTorus d)) := dense_addSubmonoidClosure_iff_addSubgroupClosure.2
    (supportLeCard (AddSubgroup.closure (range a)).topologicalClosure isClosed_closure fun k q => ind k fun σ =>
      ha σ ▸ (mFourierEqProd k _).symm.trans (q _ (subset_closure (AddSubgroup.subset_closure ⟨σ, rfl⟩))))
  have st : ∀ S : Set (d → ℂ), (∀ σ, MapsTo (l σ * ·) S S) → ∀ b ∈ AddSubmonoid.closure (range a), MapsTo (E b * ·) S S := fun S q b k => by
    induction k using AddSubmonoid.closure_induction with
    | mem _ k => obtain ⟨σ, rfl⟩ := k; exact ha σ ▸ q σ
    | zero => exact fun x k => mem_of_eq_of_mem (funext fun j => by simp [E]) k
    | add b b' _ _ i i' => exact fun x k => by simpa only [addEqPow_12, mul_assoc] using i (i' k)
  have addBound_2 : ∀ x : d → ℂ, Continuous fun b => E b * x := fun x => Continuous.mul (continuous_pi fun j => by unfold E; fun_prop) continuous_const
  have hIsTranscendenceBasisEqIs : ∀ b, E b * u ∈ Ω := fun b => by
    obtain ⟨s, s1, s2⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)).and (eventually_nhdsWithin_of_eventually_nhds
      ((Continuous.tendsto' (f := fun s : ℝ => s • u) (by fun_prop) 1 u (one_smul _ _)).eventually (o.eventually_mem h)))).exists
    have s0 : 0 < s := one_pos.trans s1
    have := ofRealIdentity.combo_interior_closure_mem_interior (o.interior_eq.symm ▸ z) (map_mem_closure (addBound_2 (s • u)) (totalDegreeIffEval b) fun b k => st Ω m1 b k s2)
      (sub_pos.2 (inv_lt_one_of_one_lt₀ s1)) (inv_pos.2 s0).le (sub_add_cancel 1 s⁻¹)
    rw [smul_zero, zero_add, mul_smul_comm, inv_smul_smul₀ s0.ne'] at this
    exact interior_subset this
  have tFImpl : ∀ b, F (E b * u) = 0 := congrFun (Continuous.ext_on totalDegreeIffEval (analyticAtGtPolynomial.continuousOn.comp_continuous (addBound_2 u) hIsTranscendenceBasisEqIs) continuous_const
    fun b k => pairIdentity _ (st Z hZImpl b k hUMemZ))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun w : d → ℂ => fun j => exp (w j) * u j)
    (by fun_prop) 0 u (by simp)).eventually (o.eventually_mem h))
  have logLeNatAbs : Tendsto (fun w : d → ℂ => fun j => log (w j / u j)) (𝓝 u) (𝓝 0) := tendsto_pi_nhds.2 fun j => by
    have : ContinuousAt (fun w : d → ℂ => log (w j / u j)) u := 
      ContinuousAt.clog ((continuous_apply j).continuousAt.div_const _) (by simp [n j])
    simpa [n j] using this.tendsto
  refine analyticAtGtPolynomial.eqOn_zero_of_preconnected_of_eventuallyEq_zero ofRealIdentity.isPreconnected h
    (((logLeNatAbs.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by positivity))).and
      (eventually_all.2 fun j => ((continuous_apply j).tendsto u).eventually_ne (n j))).mono fun w k => ?_)
  obtain ⟨L, hL⟩ : ∃ L : d → ℂ, ∀ j, log (w j / u j) = L j := ⟨_, fun _ => rfl⟩
  have k1Impl : ‖L‖ < ε / 3 := by simpa only [hL, dist_zero_right] using Metric.mem_ball.1 k.1
  have aG : AnalyticOnNhd ℂ (fun s : ℂ => F fun j => exp (((L j).im + s * (L j).re) * I) * u j) (Metric.ball 0 2) := fun s q =>
    (analyticAtGtPolynomial _ (hε _ (mem_ball_zero_iff.2 ((pi_norm_lt_iff ε0).2 fun j => by
      have := mem_ball_zero_iff.1 q
      have := norm_le_pi_norm L j
      have := abs_im_le_norm (L j)
      have := abs_re_le_norm (L j)
      rw [norm_mul, norm_I, mul_one]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (L j).re, norm_nonneg s])))).comp (f := fun s : ℂ => fun j => exp (((L j).im + s * (L j).re) * I) * u j)
      (analyticAt_pi_iff.2 fun j => by fun_prop)
  have tr : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t q => ofReal_ne_zero.2 q⟩
  have := aG.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected (Metric.mem_ball_self two_pos)
    (tr.frequently (.of_forall fun t => by
      have := tFImpl fun j => ((((L j).im + t * (L j).re) / (2 * Real.pi) : ℝ) : UnitAddCircle)
      rw [unitAddCircleEqExp] at this
      push_cast at this
      exact this)) (x := -I) (by simp)
  refine (congrArg F (funext fun j => ?_)).trans this
  rw [show ((L j).im + -I * (L j).re) * I = L j by linear_combination re_add_im (L j) - (L j).re * I_mul_I, ← hL,
    exp_log (div_ne_zero (k.2 j) (n j)), div_mul_cancel₀ _ (n j)]
end

open PureShimura PureShimura.IntegralExpansions PureShimura.IntegralExpansions.isAlgebraicInProof_150 PureShimura.L PureShimura.SubmoduleCondition_4 Matrix
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)
theorem evalNeZero_18 (boundedDegreePolynomial : SubringBaseCondition) (fpImpl : H.BaseConditionMvPolynomialCondition) (addBound_2 : mvPolynomialInProof_2.BasisDifferentiableCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) : ValuationSubringOneCondition := by
  intro D 𝔱 ρ M r w δ f _ M0 M3Impl residueEqZero hTendstoIdentity_9 hf h0
  obtain ⟨-, valuationLePow, -, ⟨O, oneMemPow, powBoundInProof⟩, ψ, -, p⟩ := addBound_2 D
  obtain ⟨K, -⟩ := ch D
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 f hf).2.1
  obtain ⟨_, θ, 𝒯, B⟩ := boundedDegreePolynomial D M M0 M3Impl
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨ι, hMFourier⟩ : ∃ ι : (Fin (complexDimension D.L D.y₀) → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ, ∀ u, ι u = ∑ j, u j • ρ.e (ρ.J j, 0) :=
    ⟨Fintype.linearCombination ℂ fun j => ρ.e (ρ.J j, 0), fun u => Fintype.linearCombination_apply _ _ _⟩
  have cd : ∀ u j, ρ.e.coord (ρ.J j, 0) (ι u) = u j := fun u j => by simp [hMFourier, Finsupp.single_apply]
  have valuationLtOne_3 : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => uIdentity_17 (by simpa [sumEqSub_5] using submoduleInProof_458 ρ (ρ.J j, 0))
  have permInProof_14 : ∀ u, D.pm D.y₀ *ᵥ ι u = ι u := fun u => by simp only [hMFourier, mulVec_sum, mulVec_smul, valuationLtOne_3]
  have coeffIffRange : ∀ y ∈ D.X, ∃ u, ι u = D.co D.y₀ y := fun y m => by
    obtain ⟨v, e⟩ := (powBoundInProof.le ⟨y, m, rfl⟩).2
    rw [← LinearMap.mem_range, ← e, ← ρ.e.sum_repr v, map_sum]
    refine sum_mem fun ⟨σ, c⟩ _ => ?_
    rw [map_smul, mulVecLin_apply]
    refine Submodule.smul_mem _ _ ?_
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      by_cases c0 : c = 0
      · exact ⟨Pi.single j 1, by simp [c0, valuationLtOne_3, hMFourier, Pi.single_apply]⟩
      · rw [(submoduleInProof_458 ρ _).pm (by rw [sumEqSub_5]; fin_cases c <;> simp at c0 ⊢; norm_num)]; exact zero_mem _
    · rw [(submoduleInProof_458 ρ _).pm (by rw [Finset.sum_eq_zero fun j _ => valuationSubringArithmeticAction.submoduleInProof_181 fun r => z ⟨j, r⟩]; simp)]; exact zero_mem _
  have cg : ∀ (α : FlipCondition D.n ℚ) y, idealEqFinrank α *ᵥ comapIdentity y = comapIdentity (algebraicIndependentEqZero α y) := fun α y => ((comapIdentityEqOfReal _ y).trans (congrArg (· *ᵥ comapIdentity y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  have tm : ∀ (α β : FlipCondition D.n ℚ) y, algebraicIndependentEqZero (D := D) (D' := D) (α * β) y = algebraicIndependentEqZero α (algebraicIndependentEqZero β y) := fun α β y =>
    (congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec _ _ _).symm
  choose k hk using fun σ => (hTendstoIdentity_9 σ).1
  choose β b1Impl b2Impl b3Impl _ using fun σ => (hk σ).2.2
  have g : ∀ σ, L.MvPolynomialIsHomogeneousCondition D.L (idealEqFinrank (δ σ)) := fun σ => Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ (hk σ).2.1.1
  have fx : ∀ σ τ, idealEqFinrank (δ σ) *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun σ τ => Submodule.span_le
    (p := LinearMap.eqLocus (idealEqFinrank (δ σ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.mvPolynomialIdentity_22 (R := ℂ) _ a).trans (congrArg _ ((hTendstoIdentity_9 σ).2.1 a m))) (ρ.tor τ)
  choose l hl using fun σ => valuationSubringArithmeticAction.existsEqOrNeOneSmul ρ.wt (g σ) (fx σ)
  have mv : ∀ σ y u, ι u = D.co D.y₀ y → ι ((fun j => l σ (ρ.J j, 0)) * u) = D.co D.y₀ (algebraicIndependentEqZero (δ σ) y) := fun σ y u e => by
    rw [mvPolynomialIdentity_37 (g σ) (G' := idealEqFinrank (β σ)) ((Top.U.mvPolynomialIdentity_15 _ _).symm.trans (by rw [b3Impl]; exact Top.U.mvPolynomialEqOne))
      (smul_right_injective _ I_ne_zero (by simp only [← mulVec_smul, ρ.subgroupZMod_3, mulVec_sum, fx])) (cg _ y), ← e]
    simp only [hMFourier, mulVec_sum, mulVec_smul, hl, smul_smul, Pi.mul_apply, mul_comm]
  obtain ⟨γ, g1, g2⟩ : ∃ γ ∈ D.subMembership M, ∏ j, ρ.e.coord (ρ.J j, 0) (D.co D.y₀ (arithmeticAction γ D.y₀)) ≠ 0 := by
    by_contra! q
    have ev : ∀ ξ : MatrixMvPolynomialCondition D.n ℂ, MvPolynomial.eval ξ (∏ j, ∑ i, .X i * .C (ρ.e.coord (ρ.J j, 0) fun s => if i = s then 1 else 0)) =
        ∏ j, ρ.e.coord (ρ.J j, 0) ξ := fun ξ => by
      simp only [map_prod, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact Finset.prod_congr rfl fun j _ => (LinearMap.pi_apply_eq_sum_univ _ ξ).symm
    obtain ⟨s, s0, s1, s2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
      (eventually_nhdsWithin_of_eventually_nhds (isOpenMemTarget oneMemPow powBoundInProof p (permInProof_14 1)))).exists
    have := (fpImpl D M _ θ 𝒯 M0 M3Impl B).1 _ y0Impl _ (fun γ m => (ev _).trans (q γ m)) _ s1
    rw [ev, s2, ← map_smul] at this
    exact Finset.prod_ne_zero_iff.2 (fun j _ => by rw [cd]; simpa using s0) this
  have x0 : arithmeticAction γ D.y₀ ∈ D.X := (((canonicalHeights D M).1 γ).1 g1).1.2.le ⟨_, y0Impl, rfl⟩
  obtain ⟨u, hu⟩ := coeffIffRange _ x0
  have xIdentity_15 := (LinearMap.toContinuousLinearMap ι).analyticAt
  have := sMemEval (Ω := ι ⁻¹' (D.co D.y₀ '' D.X)) (F := φ ∘ ι) (u := u) (Z := {u | ∃ t ∈ Submonoid.closure (range δ),
      algebraicIndependentEqZero t (arithmeticAction γ D.y₀) ∈ D.X ∧ ι u = D.co D.y₀ (algebraicIndependentEqZero t (arithmeticAction γ D.y₀))}) (fun σ j => l (ρ.J σ) (ρ.J j, 0))
    ((Set.ext fun u => ⟨fun m => powBoundInProof.ge ⟨m, ι u, permInProof_14 u⟩, fun m => (powBoundInProof.le m).1⟩ : ι ⁻¹' O = ι ⁻¹' (D.co D.y₀ '' D.X)) ▸
      oneMemPow.preimage ι.continuous_of_finiteDimensional)
    (by
      rw [show D.co D.y₀ '' D.X = K.B.mulVecLin.restrictScalars ℝ '' K.Ω from Set.ext fun ξ => ⟨fun ⟨y, m, e⟩ =>
        ⟨_, (K.bij.2 y m).1, (K.bij.2 y m).2.2.trans e⟩, fun ⟨v, m, e⟩ => ⟨_, (K.bij.1 v m).1,
          ((K.bij.2 _ (K.bij.1 v m).1).2.2.symm.trans (congrArg _ (K.bij.1 v m).2)).trans e⟩⟩]
      exact (K.op.2.1.linear_image _).linear_preimage (ι.restrictScalars ℝ))
    (((LinearMap.toContinuousLinearMap (LinearMap.pi fun j => ρ.e.coord (ρ.J j, 0))).lipschitz.isBounded_image valuationLePow).subset
      fun u m => ⟨_, m, funext (cd u)⟩)
    ⟨_, y0Impl, coeffEqZero.trans (map_zero ι).symm⟩ (fun u m => (a _ m).comp (xIdentity_15 u))
    (fun σ => Set.ext fun v => ⟨by rintro ⟨u, ⟨y, m, e⟩, rfl⟩; exact ⟨_, (hk _).2.1.2 y m, (mv _ y u e.symm).symm⟩, fun ⟨y, m, e⟩ => by
      obtain ⟨u, q⟩ := coeffIffRange _ ((b1Impl (ρ.J σ)).2 y m)
      have := mv (ρ.J σ) (algebraicIndependentEqZero (β (ρ.J σ)) y) u q
      rw [← tm, b3Impl, isAlgebraicInProof_150.adjoinIff, e] at this
      exact ⟨u, ⟨_, (b1Impl _).2 y m, q.symm⟩, funext fun j => (cd _ j).symm.trans ((congrArg _ this).trans (cd v j))⟩⟩)
    (fun k q => funext fun σ => by
      have lv : ∀ i, w.V.valuation (l (ρ.J σ) (ρ.J i, 0)) = if i = σ then w.V.valuation r else 1 := fun i => by
        have := (hTendstoIdentity_9 (ρ.J σ)).2.2.2 _ (if i = σ then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by rw [ρ.wt]; simp [eq_comm]) (hl _ _)
        split_ifs at this ⊢ <;> simpa using this
      have := congrArg w.V.valuation (q σ)
      simp only [map_prod, map_zpow₀, lv, map_one, ite_pow, _root_.one_zpow, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
      exact (zpow_eq_one_iff_right₀ zero_le' w.lt.ne).1 this)
    (fun σ u ⟨t, t1, t2, t3Impl⟩ => ⟨δ (ρ.J σ) * t, mul_mem (Submonoid.subset_closure ⟨_, rfl⟩) t1, by
      rw [tm]; exact ⟨(hk _).2.1.2 _ t2, mv _ _ u t3Impl⟩⟩)
    (fun u ⟨t, t1, t2, t3Impl⟩ => ((congrArg φ t3Impl).trans (b _ t2).symm).trans (h0 t t1 γ g1))
    ⟨1, one_mem _, by rw [isAlgebraicInProof_150.adjoinIff]; exact ⟨x0, hu⟩⟩ ⟨_, x0, hu.symm⟩
    fun j => (cd u j).symm.trans_ne (hu ▸ Finset.prod_ne_zero_iff.1 g2 j (Finset.mem_univ _))
  intro y m
  obtain ⟨v, e⟩ := coeffIffRange y m
  exact ((b y m).trans (congrArg φ e.symm)).trans (this v ⟨y, m, e.symm⟩)

end PureShimuraBounds.M.EventuallyNhdsWithinOfEventuallyTheory
