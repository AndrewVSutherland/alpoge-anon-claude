module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety

variable {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}

theorem valuationBound_77 (hFE : NumberFieldCharZeroCondition) (hMulDistinct_2 : RankDimCondition) (hCF : NumberFieldAffineOpensCondition_2)
    (𝒜 : V.Atlas q s) (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderImpl : ∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) {K : V.Divisor} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ)) (hκ : K.EqnCondition_3 (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : ArithmeticCondition_2 O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * arithmeticEqMvPolynomial (⇑aevalEqPolynomial) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have hValueNonneg_22 : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have hConstantCoeffEqZero : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, hOneBound_27, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • dimInProof_4 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.coordinates i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (hMulDistinct_2 k V) aevalEqPolynomial
  have padicValNatInProof_3 : ∀ z : Fin V.dim → V.K, E (dimInProof_4 z) = arithmeticEqMvPolynomial (⇑aevalEqPolynomial) z := fun z => hE z
  have hτ : E (dimInProof_4 𝒜.τ) = 1 := by
    rw [padicValNatInProof_3]
    unfold arithmeticEqMvPolynomial
    have : (Matrix.of fun a b => aevalEqPolynomial b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [hderImpl, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * arithmeticEqMvPolynomial (⇑aevalEqPolynomial) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, padicValNatInProof_3] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hValueNonneg_22, hConstantCoeffEqZero] at key
  refine ⟨I, ?_⟩
  have hvalImpl : κ / φ * arithmeticEqMvPolynomial (⇑aevalEqPolynomial) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : arithmeticEqMvPolynomial (⇑aevalEqPolynomial) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [hvalImpl]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hOneBound_27
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end Arithmetic.CompleteVarieties.LiftCondition_4
