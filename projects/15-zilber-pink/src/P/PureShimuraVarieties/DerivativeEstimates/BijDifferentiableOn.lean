import P.PureShimuraVarieties.GaloisActionOnPoints.Chart
import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Chart

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.P
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData BasisDifferentiableCondition)
variable {D : Dt} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {γ δ : memPts D.n}

theorem logBound_2 (y : MatrixMvPolynomialCondition D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem powGtMem (h : f ∈ D.castGtDet) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.castGtDet :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem powGt (h : D.OpensDifferentiableAtToMulData f) (h' : D.OpensDifferentiableAtToMulData f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.OpensDifferentiableAtToMulData fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem elimGt_7 {ι : Type} {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i, D.OpensDifferentiableAtToMulData (F i)) (s : Finset ι) : D.OpensDifferentiableAtToMulData fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def subalgebraInProof_6 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := D.castGtDet
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (logBound_2 y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (logBound_2 y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def aInProof_2 (F : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ subalgebraInProof_6 D
section
variable {F F' : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ}
theorem sumIdentity_5 {ι : Type} (s : Finset ι) {u : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i, u i ∈ subalgebraInProof_6 D) : (fun y => ∑ i ∈ s, u i y) ∈ subalgebraInProof_6 D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem aInProof_2.const (A : FlipCondition D.n ℂ) : aInProof_2 fun _ => A := fun i j => (subalgebraInProof_6 D).algebraMap_mem (A i j)
theorem aInProof_2.add (h : aInProof_2 F) (h' : aInProof_2 F') : aInProof_2 fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem aInProof_2.smul (h : aInProof_2 F) (c : ℂ) : aInProof_2 fun y => c • F y := fun i j => (subalgebraInProof_6 D).smul_mem (h i j) c
theorem aInProof_2.mul (h : aInProof_2 F) (h' : aInProof_2 F') : aInProof_2 fun y => F y * F' y := fun i j =>
  sumIdentity_5 Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem aInProof_2.det (h : aInProof_2 F) : (fun y => (F y).det) ∈ subalgebraInProof_6 D := by
  simp only [det_apply']
  exact sumIdentity_5 _ fun σ => mul_mem ((subalgebraInProof_6 D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem pullIff (c : MatrixIsOpenConvexIsConnectedData D) : D.OpensDifferentiableAtToMulData f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v hvImpl => by
      rw [← (c.bij.2 _ (c.bij.1 v hvImpl).1).2.2, (c.bij.1 v hvImpl).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v hvImpl => ⟨_, (c.bij.1 v hvImpl).1, e v hvImpl⟩).congr
      fun v hvImpl => (b _ (c.bij.1 v hvImpl).1).trans (congrArg φ (e v hvImpl))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem continuousOnGtFderiv (c : MatrixIsOpenConvexIsConnectedData D) (h : D.OpensDifferentiableAtToMulData f) : ContinuousOn f D.X :=
  ((((pullIff c).1 h).continuousOn.comp c.analyticAtGtPolynomial.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem isOpenMemTarget (c : MatrixIsOpenConvexIsConnectedData D) {v : Fin c.N → ℂ} (hvImpl : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds hvImpl)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.analyticAtGtPolynomial.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem pullIffMono (c : MatrixIsOpenConvexIsConnectedData D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i, D.OpensDifferentiableAtToMulData (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.OpensDifferentiableAtToMulData f := (pullIff c).2 fun v hvImpl => by
  obtain ⟨r, p, s, K, k1Impl, k2Impl, k3⟩ := isOpenMemTarget c hvImpl
  have t := ((u K k1Impl k2Impl).comp c.pt).mono k3
  have d := fun i => ((pullIff c).1 (h i)).mono s
  exact (SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtInProof_8 p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.valuationEqOne_6 hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.aevalNeIdeal (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem arithmeticActionMembership (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem arithmeticActionIdentity (γ δ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (idealIdentityIdentity_2 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticActionEqEval (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (1 : memPts D.n) y = y := (congrArg (· *ᵥ y) idealIdentityEqOne).trans (one_mulVec y)
theorem mulIdentity_14 (γ δ : memPts D.n) : adjoinEqA D (γ * δ) = adjoinEqA D γ * adjoinEqA D δ := idealIdentityIdentity_2 γ δ
theorem arithmeticActionMembership_2 (c : MatrixIsOpenConvexIsConnectedData D) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (m : f ∈ D.castGtDet) : (fun y => f (arithmeticAction γ y)) ∈ D.castGtDet := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (hvImpl : v ∈ c.Ω) => c.bij.2 _ (arithmeticActionMembership h (c.bij.1 v hvImpl).1)
  obtain ⟨A, p, e⟩ := (idealIdentity ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pullIff c).2 ((((pullIff c).1 a).comp (c.differentiableAtGtTop γ h).differentiableOn fun v hvImpl => (mm v hvImpl).1).congr
    fun v hvImpl => congrArg f (mm v hvImpl).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (arithmeticActionMembership h hy)).trans ?_⟩
  have : ‖arithmeticAction γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : BasisAevalIdentityCondition)
include cn
theorem matrixSumApply : aInProof_2 (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : aInProof_2 fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sumIdentity_5 _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((subalgebraInProof_6 D).algebraMap_mem _)
  have := ((aInProof_2.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem castGtMembership (g : FlipCondition D.n ℂ) : D.castGt g ∈ D.castGtDet :=
  ((((aInProof_2.const _).mul (matrixSumApply cn)).mul (aInProof_2.const _)).add (aInProof_2.const _)).det
theorem valuationSubringValuation (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) : D.castGt (adjoinEqA D γ) y ≠ 0 ∧
    (∀ g, D.castGt (g * adjoinEqA D γ) y = D.castGt g (arithmeticAction γ y) * D.castGt (adjoinEqA D γ) y) ∧
      cardEqT D (arithmeticAction γ y) * ‖D.castGt (adjoinEqA D γ) y‖ ^ 2 = cardEqT D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (mulEqArithmeticAction h).1 y hy _ ((mulEqArithmeticAction h).2.2 y hy)
  rw [show (adjoinEqA D γ).map star = adjoinEqA D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (mulEqArithmeticAction h).1.1] at c
  exact ⟨a, b, c⟩
theorem castGtEqOne (hy : y ∈ D.X) : D.castGt 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem addBoundIdeal (addBound_2 : BasisDifferentiableCondition) (lv : F.CanonicalHeightsImpl) : SubalgebraCastGtCondition := fun D => by
  obtain ⟨c, -⟩ := addBound_2 D
  have m : ∀ γ k f, ArithmeticActionCondition_2 D.L D.y₀ γ → f ∈ D.castGtDet → idealInProof D γ k f ∈ D.castGtDet := fun γ k f h m =>
    powGtMem (arithmeticActionMembership_2 c h ((subalgebraInProof_6 D).mul_mem m ((subalgebraInProof_6 D).pow_mem (castGtMembership cn (adjoinEqA D γ⁻¹)) k))) fun y hy => by
      have e := (valuationSubringValuation cn h hy).2.1 (adjoinEqA D γ⁻¹)
      rw [show adjoinEqA D γ⁻¹ * adjoinEqA D γ = 1 from (idealIdentityIdentity γ).2, castGtEqOne cn hy] at e
      rw [idealInProof, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨subalgebraInProof_6 D, fun _ => Iff.rfl⟩, castGtMembership cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (arithmeticActionMembership h hy))⟩⟩⟩
  · obtain ⟨b1Impl, b2Impl⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ b1Impl)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (b2Impl s r).mul_left _).mul_right _⟩) _ (arithmeticActionMembership h hy)
    have e1 := (valuationSubringValuation cn h hy).2.1 (adjoinEqA D (γ * δ * γ⁻¹))
    rw [← mulIdentity_14, inv_mul_cancel_right, mulIdentity_14, (valuationSubringValuation cn b1Impl hy).2.1] at e1
    rw [← arithmeticActionIdentity, inv_mul_cancel_right, arithmeticActionIdentity, ← adjoinEqA] at e
    rw [idealInProof, idealInProof, e, ← adjoinEqA, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (valuationSubringValuation cn h (arithmeticActionMembership b1Impl hy)).1)
      (pow_ne_zero _ (valuationSubringValuation cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (valuationSubringValuation cn h hy).1
    rw [idealInProof, norm_div, norm_pow, ← (valuationSubringValuation cn h hy).2.2]
    field_simp
    ring

end PureShimura.AutomorphicForms.P
