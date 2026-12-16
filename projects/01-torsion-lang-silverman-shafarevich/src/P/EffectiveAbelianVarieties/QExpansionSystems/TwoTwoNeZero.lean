import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco
import P.EffectiveAbelianVarieties.ComputableUniformBounds.CoverIdentity
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FieldIdentity
import P.EffectiveAbelianVarieties.QExpansionSystems.FoundationsLemmas

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem AddSubgroupDifferentiableData.shift (h : AddSubgroupDifferentiableData f Λ) (v : Fin g → ℂ) : AddSubgroupDifferentiableData (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.matrixIsSymm _ _ _ e

private theorem dNeMul (h : subringMvPolynomial Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : toLexInProof (Fin g) 2,
    expInProof_9 2 Ω ((2 : ℂ) • w) b = d * phaseInProof_2 b * periodPair 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := cNeValuationIdentity h a
  obtain ⟨d, d₀, hd⟩ := dNeValuationIdentity (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [smulFstSmulSndEq, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, expInProof_9, e]
  ring

private theorem iffHdInfinitePlace (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (w w' : Fin g → ℂ) :
    ExpCondition_8 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, periodPair 2 Ω w = a • periodPair 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := dNeMul h w
  obtain ⟨d', d₁, hd'⟩ := dNeMul h' w'
  constructor
  · rintro ⟨κ, infinitePlaceInProof, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : phaseInProof_2 b ≠ 0 := valueNeZero_7 _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero infinitePlaceInProof d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (inlIdentitySmulSmul h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem twoTwoNeZero : MatrixSiegelCondition_13 := by
  intro g Ω Ω' h h' k
  have mulMemOfReal (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, periodPair 2 Ω w = a • periodPair 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (iffHdInfinitePlace h h' w _).1 (mulMemOfReal z' ▸ e)⟩
  obtain ⟨v, hvImpl⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (inlIdentitySmulSmul h).coverIdentity ((inlIdentitySmulSmul h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (iffHdInfinitePlace h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, mulMemOfReal, mulMemOfReal, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end ExplicitAbelianVarieties
