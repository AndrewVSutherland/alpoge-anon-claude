import P.PureShimuraVarieties.HermitianSymmetricDomains.Depth
import P.PureShimuraVarieties.HermitianSymmetricDomains.ValueEqZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.YLeMinpolyIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Filter PureShimura.L PureShimura.H
open Module (finrank)

open Polynomial in
theorem inlGt (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (red : SubmoduleIsHomogeneousCondition) (existsSubmoduleDual : AnalyticAtFderivCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lo : Z.SubringSubCondition_3) (valuationEqMatrix : BaseExpCondition)
    (grImpl : MvPolynomialExpCondition_2) (existsLeNatAbs : topInProof_5) (S : EvenAevalIdentityValuationData) : IsCompactNNRealCondition S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := addBound_2 D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := yLeMinpolyIdentity existsSubmoduleDual leCiSupBddAboveRangeLe minpolyIdentity cn lo valuationEqMatrix existsLeNatAbs c b
  obtain ⟨c₀, PP, c0, evalEqFderiv⟩ := red D
  obtain ⟨k₁, k1Impl, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := valueEqZero_346 (D := D) grImpl ((isKillingDistinct D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := evalLePow_4 (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := evalEqFderiv y hi.1
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ
  obtain ⟨o', ws', md'⟩ := TorCondition.algebraicIndependentEqZero canonicalHeights injMatrix g o
  have hValuePos_3 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have logLeSubmodule : 2 ≤ X₀ := by linarith
  have tendstoGtAtTop : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hValuePos_3 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, y1Impl, oneLtValuation⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (TorCondition.mulVecLinInProof g d) (by linarith) (by linarith) (by
    rw [Z.submonoidCondition.arithmeticActionIdentity_31 b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth auImpl hi ho))
  rw [md'] at oneLtValuation
  have DerivationMvPowerSeriesCondition : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at y1Impl oneLtValuation DerivationMvPowerSeriesCondition mono
  have hSetoidIdentity : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) oneLtValuation
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N aevalMemSubmodule n m => ?_⟩
  obtain ⟨x, x1, x2Impl⟩ := ws'.ge ⟨aevalMemSubmodule.hom.2 _ o'.1, m⟩
  replace x2Impl : arithmeticAction γ x = matrixInProof_4 α *ᵥ arithmeticAction γ y := x2Impl
  have normLeC := (IsAlgebraicCondition_2.algebraMapIffMul (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (inv_mem hγ))).mul (aevalMemSubmodule.mul (IsAlgebraicCondition_2.algebraMapIffMul g))
  rw [one_mul, mul_one] at normLeC
  have ex : W.aevalIff_2 (algebraMapIffMul γ⁻¹ * (α * algebraMapIffMul γ)) y = x := by
    show matrixInProof_4 (algebraMapIffMul γ⁻¹ * (α * algebraMapIffMul γ)) *ᵥ y = x
    rw [mulIdentity_4, mulIdentity_4, ← mulVec_mulVec, ← mulVec_mulVec, TorCondition.matrixEqArithmeticAction, TorCondition.matrixEqArithmeticAction, ← x2Impl, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
  have z1Impl := z _ _ normLeC.hom normLeC.totalDegreeIffEval (((Real.log_le_iff_le_exp (Nat.cast_pos.2 normLeC.totalDegreeIffEval.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, mvPolynomialSubring⟩ := (b.sep x x1.1 _ (TorCondition.aevalMemO g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at z1Impl
  rw [← x2Impl, mvPolynomialSubring]
  exact (mvPolynomialIdentity_11 hΦ s (M.θ 3 x ∘ I)).trans (by rw [z1Impl, mul_zero])

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
