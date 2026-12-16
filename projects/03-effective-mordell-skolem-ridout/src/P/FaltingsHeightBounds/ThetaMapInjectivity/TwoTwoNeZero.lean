import P.EffectiveAbelianVarieties.ComputableUniformBounds.CoverIdentity
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FieldIdentity
import P.FaltingsHeightBounds.ThetaMapInjectivity.LtOfLeOfLtMulLeMulLeft
import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5

noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties

variable {g : ℕ} {ι : Type} [Fintype ι]

theorem addGt_153 {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    (h : AddSubgroupDifferentiableData f Λ) (w₀ : Fin g → ℂ) : AddSubgroupDifferentiableData (fun w => f (w + w₀)) Λ where
  differentiable := h.differentiable.comp (differentiable_id.add_const w₀)
  ne_zero z := h.ne_zero (z + w₀)
  matrixIsSymm z t c e := by
    rw [fderiv_comp_add_right] at e
    exact h.matrixIsSymm (z + w₀) t c e
  fibre z w := by
    rw [h.fibre (z + w₀) (w + w₀), add_sub_add_right_eq_sub]
  compact := by
    obtain ⟨K, hK, hc⟩ := h.compact
    refine ⟨(fun x => x - w₀) '' K, hK.image (continuous_id.sub continuous_const), fun z => ?_⟩
    obtain ⟨w, hw, hm⟩ := hc (z + w₀)
    refine ⟨w - w₀, ⟨w, hw, rfl⟩, ?_⟩
    rwa [show z - (w - w₀) = z + w₀ - w by abel]

private def arithmeticAbelianHeights_14 (c : CharZeroDerivationRankGermData g 2) : ℂ :=
  ex (-(arithmeticAbelianHeights_95 2 c ⬝ᵥ arithmeticAbelianHeights_44 2 c))

private theorem valueNeZero_415 (c : CharZeroDerivationRankGermData g 2) : arithmeticAbelianHeights_14 c ≠ 0 :=
  valueNeZero_7 _

private theorem periodPairEqMul_2 {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : Ω.IsSymm) (w : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g 2) :
    periodPair 2 Ω w c = arithmeticAbelianHeights_14 c * expInProof_9 2 Ω ((2 : ℂ) • w) c := by
  rw [mulAssocDotProductAddEq mvPowerSeriesPderiv w c]
  simp [arithmeticAbelianHeights_14, expInProof_9]

private theorem iffSmulApplySmulEqMul_3 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : Ω.IsSymm)
    (isSymmInProof_34 : Ω'.IsSymm) (w w' : Fin g → ℂ) (a : ℂ) :
    periodPair 2 Ω w = a • periodPair 2 Ω' w' ↔
      expInProof_9 2 Ω ((2 : ℂ) • w) = a • expInProof_9 2 Ω' ((2 : ℂ) • w') := by
  constructor <;> intro e <;> funext c <;> have e' := congrFun e c <;>
    simp only [Pi.smul_apply, smul_eq_mul, periodPairEqMul_2 mvPowerSeriesPderiv, periodPairEqMul_2 isSymmInProof_34] at e' ⊢
  · exact mul_left_cancel₀ (valueNeZero_415 c) (by rw [e']; ring)
  · rw [e']; ring

theorem twoTwoNeZero : MatrixSiegelCondition_13 := by
  intro g τ τ' hτ hτ' hMvPolynomialEqK
  have h : subringMvPolynomial τ := hτ
  have h' : subringMvPolynomial τ' := hτ'
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have k : ∀ w, ∃ w', ∃ a : ℂ, periodPair 2 τ w = a • periodPair 2 τ' w' := by
    intro w
    obtain ⟨z', κ, hκ, e⟩ := hMvPolynomialEqK ((2 : ℂ) • w)
    refine ⟨(2 : ℂ)⁻¹ • z', κ⁻¹, (iffSmulApplySmulEqMul_3 h.1 h'.1 _ _ _).2 ?_⟩
    rw [smul_inv_smul₀ two, e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨w₀, a₀, e₀⟩ := k 0
  have emb' := addGt_153 (inlIdentitySmulSmul h') w₀
  have k' : ∀ w, ∃ w', ∃ a : ℂ, periodPair 2 τ w = a • (fun v => periodPair 2 τ' (v + w₀)) w' := by
    intro w
    obtain ⟨w', a, e⟩ := k w
    exact ⟨w' - w₀, a, by simpa using e⟩
  obtain ⟨T, -, hT⟩ := (inlIdentitySmulSmul h).coverIdentity emb' k' ⟨a₀, by simpa using e₀⟩
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • w₀, fun z => ?_⟩
  obtain ⟨a, e⟩ := hT ((2 : ℂ)⁻¹ • z)
  have e2 := (iffSmulApplySmulEqMul_3 h.1 h'.1 _ _ a).1 e
  rw [smul_inv_smul₀ two, smul_add, ← map_smul, smul_inv_smul₀ two] at e2
  have ha : a ≠ 0 := by
    rintro rfl
    exact (inlIdentitySmulSmul h).ne_zero _ (by rw [e, zero_smul])
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [LinearMap.toMatrix'_mulVec, e2, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rfl

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory
