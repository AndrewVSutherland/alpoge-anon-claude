import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge.coefficientNormImpl

theorem matrixIdentity_3 {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v hvImpl => ne_of_mem_sphere hvImpl one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases hvImpl : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [hvImpl, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hvImpl
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v hvImpl)] at e

variable {n : ℕ}

theorem sumIdentity_758 (w : E n) : starInProof 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [starInProof, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem normLeAdd {A : E n →L[ℝ] E n} (h : ∀ w, starInProof 1 (A w) ≤ starInProof 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [sumIdentity_758, sumIdentity_758] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem algebraMapLocalization [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : NormedAddCommGroupNormedSpace_18) (hf : AnalyticAtCondition_2 f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem natDegreeNeEval [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem integralBoundIff_3 (hf : DifferentiableAt ℂ f y) (k : Fin n) : isPullbackSpec k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [isPullbackSpec, e, natDegreeNeEval hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem subringGt_4 (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem fderivEqEq_2 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.contDiffAtInProof f y = G.contDiffAtInProof f' y := by
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, primrecGtEncode, isPullbackSpec, h.fderiv_eq]

theorem fderivIdentity_114 : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.linearEquivOfLinearMap f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem addIdentity_883 (a b c : E n) : G.lieLeNorm (a - b + c) = G.lieLeNorm a - G.lieLeNorm b + G.lieLeNorm c := by
  simp only [NormedAddCommGroupNormedSpaceCond.lieLeNorm, smul_add, smul_sub, map_add, map_sub]
  abel

theorem flipConditionEqZero : G.flipCondition 0 = 0 := by simp [NormedAddCommGroupNormedSpaceCond.flipCondition, normLeSingle]

variable [FiniteDimensional ℂ V]

theorem existsNumberFieldFinrank (h2 : ContinuousLinearMapContDiffCondition) (h4 : PosDefCommuteCondition) {B : E n →L[ℝ] E n} (hB : MatrixSingleCondition B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, decayLog, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, decayLog, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : DetPullCondition) (h2 : ContinuousLinearMapContDiffCondition) (h4 : PosDefCommuteCondition) (h5 : PosDefCommuteCondition_2) : ∃ C, ∀ (g g' : FlipCondition n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → MatrixSingleCondition A → (∀ w, starInProof g' (A w) ≤ starInProof g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, continuousLinearMapInProof, -⟩ := h2 n V G
  obtain ⟨k1Impl, k2Impl, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := matrixIdentity_3 (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((continuousLinearMapInProof.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v hvImpl => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v hvImpl
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, valuationSubringTotalDegree, linearIndependentInProof_56, -, e1, e2, pB, rfl⟩ := k2Impl g hg
  obtain ⟨-, -, B', hE2Hg, hE2Hg_2, -, -, e2', hMaxEqBy_32, rfl⟩ := k2Impl g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ hE2Hg u, by rw [ap, e2', g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L valuationSubringTotalDegree) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ valuationSubringTotalDegree, e2, ContinuousLinearMap.comp_id]
  rw [e, existsNumberFieldFinrank G h2 h4 linearIndependentInProof_56 pB, existsNumberFieldFinrank G h2 h4 hE2Hg_2 hMaxEqBy_32, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (normLeAdd fun w => ?_)) v
  have l := le (valuationSubringTotalDegree w)
  rw [((k1Impl B linearIndependentInProof_56).2.2.2.2.2 1).2.1, ((k1Impl B' hE2Hg_2).2.2.2.2.2 1).2.1,
    show B (valuationSubringTotalDegree w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem valuationIdentityContinuousLinearEq (h3 : SingleCondition) {A : E n →L[ℝ] E n} (hA : MatrixSingleCondition A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, mulLePow, valuationIdentity_8, -⟩ := h3 n V G
  have e := (mulLePow A (Jm n) (Jm n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [valuationIdentity_8, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem addIdentity_668 (h : ContDiffAtCondition_2) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.linearEquivOfLinearMap f y = G.contDiffAtInProof f y - G.N (G.contDiffAtInProof f y) + G.contDiffAtInProof (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.contDiffAtInProof f y = G.contDiffAtInProof_3 f y + G.linearEquivOfLinearMap f y := rfl
  linear_combination (norm := module) e - e'

theorem contDiffAtGt_14 (h3 : SingleCondition) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.lieLeNorm (W z) (f z)) y := by
  have hSumIdentity_77 : ∀ w, G.lieLeNorm w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [hSumIdentity_77, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (subringGt_4 (G.a' j) hf)

theorem split (h2 : ContinuousLinearMapContDiffCondition) (h3 : SingleCondition) (c : ℂ) {A : E n →L[ℝ] E n} (hA : MatrixSingleCondition A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.lieLeNorm w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.lieLeNorm W (c • G.Γ A v) - c • G.Γ A (G.lieLeNorm W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.lieLeNorm (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.lieLeNorm (A W) v) = G.lieLeNorm W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, addIdentity_883, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : NormedAddCommGroupNormedSpace_18) (h3 : SingleCondition) (hD : ContDiffAtCondition_2) (hN : ContDiffAtFderivCondition) {τ : E n → E n} {y : E n} (hτ : AnalyticAtCondition_2 τ y)
include hO h3 hD hN hτ

theorem fderivIdentity_125 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.linearEquivOfLinearMap (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.linearEquivOfLinearMap f (τ y)) := by
  have sτ := algebraMapLocalization hO hτ
  have n1 := hN n V G f τ y sτ hf
  have n2Impl := hN n V G _ τ y sτ (subringGt_4 G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (valuationIdentityContinuousLinearEq G h3 (natDegreeNeEval hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, addIdentity_668 G hD n1.1, addIdentity_668 G hD hf, fderivEqEq_2 G ev, n1.2, n2Impl.2, map_add, map_sub,
    valuationIdentityContinuousLinearEq G h3 (natDegreeNeEval hτ.self_of_nhds)]

theorem centerInvariant {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : AnalyticAtCondition_2 ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.linearEquivOfLinearMap (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.linearEquivOfLinearMap f (τ y)) := by
  have n1 := (hN n V G f τ y (algebraMapLocalization hO hτ) hf).1
  have hContDiffAtIdentity_6 := algebraMapLocalization hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨hContDiffAtIdentity_6.smul n1, ?_⟩
  rw [e ψ hContDiffAtIdentity_6, fderivIdentity_125 G hO h3 hD hN hτ hf]
  simp only [integralBoundIff_3 hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem fderivIdentity_56 (h2 : ContinuousLinearMapContDiffCondition) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : AnalyticAtCondition_2 φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.linearEquivOfLinearMap u (τ y) = 0) :
    G.linearEquivOfLinearMap (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → AnalyticAtCondition_2 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.lieLeNorm (w z) (u (τ z)))) y ∧
        G.linearEquivOfLinearMap (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.lieLeNorm (w z) (u (τ z)))) y =
          G.flipCondition (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.flipCondition (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have mvPolynomialInProof := centerInvariant G hO h3 hD hN hτ hu hφ
  have z0 : G.linearEquivOfLinearMap (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [mvPolynomialInProof.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, AnalyticAtCondition_2 (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.linearEquivOfLinearMap (fun z => G.lieLeNorm (X z) (u z)) (τ y) = G.flipCondition (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have evalFderiv : ∀ j, G.linearEquivOfLinearMap (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, flipConditionEqZero] at e
    exact e
  have T1 := fun j => centerInvariant G hO h3 hD hN hτ (subringGt_4 (G.a' j) hu) (hj j)
  have hMvPolynomialIdentity_131 := contDiffAtGt_14 G h3 hW mvPolynomialInProof.1
  have T2Impl := ((hD n V G _ y mvPolynomialInProof.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at T2Impl
  have SpanBoundArithmeticActionCondition := centerInvariant G hO h3 hD hN hτ (contDiffAtGt_14 G h3 hW' hu) hφ
  rw [bu W' hW'] at SpanBoundArithmeticActionCondition
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.lieLeNorm (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.lieLeNorm (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.lieLeNorm (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (natDegreeNeEval hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add hMvPolynomialIdentity_131).sub SpanBoundArithmeticActionCondition.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := fderivIdentity_114 G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (hMvPolynomialIdentity_131.differentiableAt (by simp)).hasFDerivAt).fun_sub (SpanBoundArithmeticActionCondition.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, T2Impl, SpanBoundArithmeticActionCondition.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, evalFderiv, map_zero, smul_zero], zero_add]

end ProjectiveVarieties.Hodge.coefficientNormImpl
