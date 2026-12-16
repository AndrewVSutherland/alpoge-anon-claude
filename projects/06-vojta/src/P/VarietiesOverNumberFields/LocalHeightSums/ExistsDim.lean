module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem existsDim_2 (hR : RankDimCondition) (hD : NumberFieldDimCondition) (hE : NumberFieldCharZeroCondition) {k : Type}
    [Field k] [NumberField k] {V : Variety k} (K : V.Divisor) (hK : K.IsHomogeneousEvalCondition) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.RegAtEqnCondition (φ • dimInProof_4 τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, aevalEqPolynomial, hderImpl⟩ := hD k V τ hτ
  obtain ⟨E, hVolumeBound, hEi⟩ := hE k V.K V.dim (hR k V) aevalEqPolynomial
  have h1 : E (dimInProof_4 τ) = 1 := by
    have hm : (Matrix.of fun i j => aevalEqPolynomial j (τ i)) = 1 := by
      ext i j
      simp [hderImpl, Matrix.one_apply]
    rw [dimInProof_4, hVolumeBound, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have hScIdentity_4 : ω = E ω • dimInProof_4 τ := by
    apply hEi
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← hScIdentity_4]

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
