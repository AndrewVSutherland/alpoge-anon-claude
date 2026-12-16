import P.SiegelModularVarieties.AnalyticZeroLoci.SMemEval
import P.PureShimuraVarieties.HermitianSymmetricDomains.PrimrecPredEncCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.FieldEqCorollaries
import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Filter Metric PureShimura.L PureShimura.H
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem yLeMinpolyIdentity (existsSubmoduleDual : AnalyticAtFderivCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lo : Z.SubringSubCondition_3) (valuationEqMatrix : BaseExpCondition) (existsLeNatAbs : topInProof_5) (c : MatrixIsOpenConvexIsConnectedData D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.KillingFormToSubmoduleCondition P c₀ y → D.SubSubmoduleCondition V y → D.MatrixSubmoduleCondition V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ castSubsemiringDep D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ PrimrecPredEncCondition θ V y (D.minpolyIdentity V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := existsMvPolynomialSingle c
  obtain ⟨c₁, c₂, isUnitComap⟩ := fieldEqCorollaries (D := D) existsLeNatAbs
  obtain ⟨w, -, hw⟩ := b.full
  have isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 _ (AutomorphicForms.P.mvPolynomialEqSum (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, evalEqFderiv⟩ := existsSubmoduleDual D P c₀ c0
  obtain ⟨A, hA⟩ := leCiSupBddAboveRangeLe D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.KillingFormToSubmoduleCondition P c₀ y → D.SubSubmoduleCondition V y → D.MatrixSubmoduleCondition V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ castSubsemiringDep D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ PrimrecPredEncCondition θ V y (D.minpolyIdentity V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := evalEqFderiv y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := sMemEval (fun i => (differentiableAtGtTop _).1 (b.differentiableAtGtTop i).1) lo Z.submonoidCondition.mulCommLinearMap (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.analyticAtLeTrans lieInProof_3 lieInProof_6 minpolyIdentity) cn b isHomogeneousIdentity m1 a
  obtain ⟨C₂, C0, l2Impl⟩ := valuationEqMatrix D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := evalLePow_4 (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d logLeSubmodule TrdegSubmoduleCondition dp
  replace he := (he X logLeSubmodule).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, t3Impl, univPiFinset⟩ := isUnitComap V y (K * B ^ 2) o (submoduleSpanInProof_4 o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have s3Impl : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (l2Impl y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have s4Impl := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl s3Impl : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have cardGt : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have synthInstanceCheckSynthOrder := norm_nonneg y
  have valuationSubringMembership : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have hLamIdentity_5 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have hMulLeMulOfNonnegRightIdentity := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) t3Impl univPiFinset fun g aevalMemSubmodule hg => ?_⟩
  rw [← prodEqMul] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => SiegelModularVarieties.F.totalDegreeEqAeval θ i (g *ᵥ c.pt v)) aevalMemSubmodule (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
