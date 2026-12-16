import P.PureShimuraVarieties.DerivativeEstimates.HasDerivAtHasDerivAtPi
import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Complex Metric Filter Topology PureShimura.L PureShimura.Z.submonoidCondition
open PureShimura.AutomorphicForms (StarCastGtCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt}

theorem normIdentity_20 {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := mvPolynomialIffEval (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem ofRealIdentity_14 (c : MatrixIsOpenConvexIsConnectedData D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (instMulIdentityCard 1) ε) ∧ (∀ h ∈ ball (instMulIdentityCard 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - instMulIdentityCard 1‖) ∧
    (∀ Z, fderiv ℂ Φ (instMulIdentityCard 1) (instMulIdentityCard (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, StarCastGtCondition D h → instMulIdentityCard (h.map ofReal) ∈ ball (instMulIdentityCard 1) ε → c.pt (Φ (instMulIdentityCard (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := AutomorphicForms.P.mvPolynomialEqSum (D := D)
  obtain ⟨F, hcoordEach, NumberFieldLamCondition⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  obtain ⟨Φ, analyticAtInProof_2, fderivInProof_4, k⟩ := rangeLeStar D _ m0 _ m0
  replace analyticAtInProof_2 : AnalyticAt ℂ Φ (instMulIdentityCard 1) := analyticAtInProof_2
  have k1Impl : ∀ᶠ g in 𝓝 (instMulIdentityCard (1 : FlipCondition D.n ℂ)), N.IsUnitCondition D g → ∃ y ∈ Set.univ, N.ComapIdentitySubmoduleCondition D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have k2Impl : ∀ᶠ g in 𝓝 (instMulIdentityCard (1 : FlipCondition D.n ℂ)), ∀ h, StarCastGtCondition D h → instMulIdentityCard (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := k1Impl.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, b1Impl, b2Impl⟩ := a (ofRealInProof r.1)
    rw [← b2Impl, AutomorphicForms.Y.yIdentity_3 b1Impl]
    exact NumberFieldLamCondition _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (instMulIdentityCard 1) := (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval F _).comp analyticAtInProof_2
  have e1 : F (Φ (instMulIdentityCard 1)) = c.cd D.y₀ := (k2Impl.self_of_nhds 1 ⟨N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec, fun y hy => by rwa [one_mulVec]⟩
    (congrArg instMulIdentityCard (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and k2Impl))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (instMulIdentityCard 1) analyticAtInProof_2.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (instMulIdentityCard (ad D.L ℂ Z))) this).trans (congrArg F (fderivInProof_4 Z rfl))
  · obtain ⟨w, hw⟩ := MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim c lieInProof_3 lieInProof_6 Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, hcoordEach]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem aevalIdentity_5 {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → FlipCondition n ℂ} (h : FamImpl δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (hLNonneg : 0 < L) (d : DifferentiableOn ℂ Φ (ball (instMulIdentityCard 1) ε)) (l : ∀ g ∈ ball (instMulIdentityCard 1) ε, ‖Φ g - v‖ ≤ L * ‖g - instMulIdentityCard 1‖)
    {U : F → G} (tendstoGtAtTop : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (submoduleInProof_24 : 0 < W) (w1Impl : δ⁻¹ ≤ W) (w2Impl : 2 * K / δ * ε⁻¹ ≤ W)
    (submoduleExpSym : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ instMulIdentityCard (H z) ∈ ball (instMulIdentityCard 1) ε ∧ Φ (instMulIdentityCard (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (instMulIdentityCard (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (instMulIdentityCard (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (instMulIdentityCard 1) (instMulIdentityCard (A w))) := by
  obtain ⟨f1, f2, f3Impl⟩ := h.fderivIdentity_3 δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ submoduleInProof_24] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ instMulIdentityCard (H z) ∈ ball (instMulIdentityCard 1) ε ∧ Φ (instMulIdentityCard (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 w2Impl))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 hLNonneg.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz tendstoGtAtTop submoduleExpSym)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : instMulIdentityCard 1 = instMulIdentityCard (H 0) := by rw [h.zero]
  have e2 : v = Φ (instMulIdentityCard (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ tendstoGtAtTop)).hasFDerivAt
  rw [← f3Impl]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (instMulIdentityCard 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (instMulIdentityCard (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => instMulIdentityCard (H z)) 0 d2 d1)).fderiv

theorem normLeFactorial_2 {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (E1Impl : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have subalgebraInProof_4 : 0 < E := one_pos.trans_le E1Impl
  have s := rangeMembership_2 (inv_pos.2 subalgebraInProof_4) u b
  have k := detLeCard_6 (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ subalgebraInProof_4]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
