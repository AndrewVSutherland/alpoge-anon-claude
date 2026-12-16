import P.SiegelModularVarieties.AnalyticZeroLoci.Row

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Complex Filter Topology Metric PureShimura.H PureShimura.Z
open PureShimura.Z.idealMvPolynomial_2 (row differentiableAtEqFderiv_3 intermediateFieldInProof_30 yMembership_9 detLeVecCons expLeS prodLeNorm)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition cardEqT StarCastGtCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {κ : Type} [Fintype κ] {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA
theorem sMemEval (lo : Z.SubringSubCondition_3) (hr : AnalyticAtFderivCondition_4) (wr : MonodromyFramework.SubringMatrixCondition) (cn : BasisAevalIdentityCondition) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 k fun y => θ y i) {v₁ : CsImpl c.N} (h₁ : v₁ ∈ c.Ω) (a : D.IsCompactIndLinearIndependentYData) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → CsImpl c.N → κ → ℂ), StarCastGtCondition D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = totalDegreeEqAeval θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos isHomogeneousIdentity fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => isHomogeneousIdentity _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := MonodromyFramework.chartImpl b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (differentiableAtEqFderiv_3 hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, B1Impl, hB⟩ := intermediateFieldInProof_30 b.differentiableAtGtTop
  obtain ⟨δ, δ0, s, K, -, toXInProof, submoduleMatrix_6⟩ := AutomorphicForms.P.isOpenMemTarget c h₁
  obtain ⟨R, hR⟩ := toXInProof.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := AutomorphicForms.P.sqrtBound (D := AutomorphicForms.P.normLeC x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, EvalEvalCondition, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, StarCastGtCondition D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t aevalMemSubmodule v hvImpl => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (aevalMemSubmodule.2 _ (c.bij.1 v (s hvImpl)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (AutomorphicForms.P.logBound_2 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (submonoidCondition.sumLeMul_2
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t aevalMemSubmodule.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (submoduleMatrix_6 hvImpl)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ aevalMemSubmodule m le hρ => ?_⟩
  have analyticAtGtPolynomial : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v hvImpl =>
    ((hA i _ (c.bij.2 _ (aevalMemSubmodule.2 _ (c.bij.1 v hvImpl).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t aevalMemSubmodule v hvImpl).1).congr
      ((c.op.1.eventually_mem hvImpl).mono fun v hvImpl => congrArg (θ · i) (c.bij.2 _ (aevalMemSubmodule.2 _ (c.bij.1 v hvImpl).1)).2.1)
  have x := yMembership_9 m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, valuationBound⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have hMem_32 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => valuationBound i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le hMem_32)
  obtain ⟨I, hI⟩ := detLeVecCons (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => valuationBound i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (expLeS ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have k1Impl := fun v (hvImpl : v ∈ ball v₁ r) => prodLeNorm (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v hvImpl =>
    (analyticAtGtPolynomial i v (s hvImpl)).differentiableAt.differentiableWithinAt) (hG t aevalMemSubmodule) δ0 hMem_32 ne ((mem_ball.1 hvImpl).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v hvImpl => ?_, fun v hvImpl => ⟨(k1Impl v hvImpl).2.1, (congrArg norm (hρ _ v (s (k1Impl v hvImpl).1))).trans_le (k1Impl v hvImpl).2.2⟩,
    mono le (le_max_right _ _) (expLeS ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (valuationBound i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (k1Impl v hvImpl).1
    exact (analyticAt_pi_iff.2 fun p => (analyticAtGtPolynomial (I p) v w).fun_div (analyticAtGtPolynomial i₀ v w) (k1Impl v hvImpl).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := differentiableAtEqFderiv_3 hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.castGt (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => totalDegreeEqAeval θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t aevalMemSubmodule v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (aevalMemSubmodule.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t aevalMemSubmodule v₁ h₁).2).trans (mul_one _)))
  have e3Impl := ((cn D).1 _ (submonoidCondition.ofRealInProof aevalMemSubmodule.1) _ x₁ _ (submonoidCondition.ofRealInProof_2 aevalMemSubmodule x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (submonoidCondition.ofRealInProof aevalMemSubmodule.1).1] at e3Impl
  replace e3Impl := e3Impl.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have j0Impl := norm_nonneg (D.castGt (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have w1Impl := AutomorphicForms.P.logBound_2 (t *ᵥ c.pt v₁)
  generalize ‖D.castGt (t.map ofReal) (c.pt v₁)‖ = j at e3Impl j0Impl ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 w1Impl ⊢
  have j1Impl : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left e3Impl (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) w1Impl
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left j1Impl
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
