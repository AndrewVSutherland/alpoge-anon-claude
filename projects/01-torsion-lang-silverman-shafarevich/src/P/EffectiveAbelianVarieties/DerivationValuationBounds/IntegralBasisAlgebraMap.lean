module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open NumberField

namespace TraceDualSpanOfBasisIsIntegralTheory

variable (L : Type) [Field L] [NumberField L]

theorem traceEqX_2 (x : L) :
    ∑ j, Algebra.trace ℚ L (x * integralBasis L j) • (integralBasis L).traceDual j = x := by
  conv_rhs => rw [← ((integralBasis L).traceDual).sum_repr x]
  simp [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]

open scoped Classical in
theorem integralBasisIdentity (ι ρ : L →ₐ[ℚ] ℂ) :
    ∑ j, ρ (integralBasis L j) * ι ((integralBasis L).traceDual j) = if ρ = ι then 1 else 0 := by
  classical
  set c : (L →ₐ[ℚ] ℂ) → ℂ := fun ρ => ∑ j, ρ (integralBasis L j) * ι ((integralBasis L).traceDual j) with hc
  have key : ∀ x, ∑ ρ, ρ x * c ρ = ι x := by
    intro x
    conv_rhs => rw [← traceEqX_2 L x, map_sum]
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_eq_sum_embeddings (E := ℂ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul]
    ring
  have hli : LinearIndependent ℂ fun σ : L →ₐ[ℚ] ℂ => ((σ : L →* ℂ) : L → ℂ) :=
    (linearIndependent_monoidHom L ℂ).comp (fun σ : L →ₐ[ℚ] ℂ => (σ : L →* ℂ))
      fun σ τ h => AlgHom.ext fun x => DFunLike.congr_fun h x
  have h0 := Fintype.linearIndependent_iff.mp hli (fun σ => c σ - if σ = ι then 1 else 0) (by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.coe_coe, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_comm (c _), key x, sub_self])
  exact sub_eq_zero.mp (h0 ρ)

theorem isIntegralDiscr_2 (j) :
    IsIntegral ℤ ((discr L : L) * (integralBasis L).traceDual j) := by
  classical
  have hb : ∀ i, IsIntegral ℤ (integralBasis L i) := fun i => by
    rw [integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  have h1 : (1 : Submodule (𝓞 L) L).restrictScalars ℤ = Submodule.span ℤ (Set.range (integralBasis L)) := by
    ext x
    rw [mem_span_integralBasis, Submodule.restrictScalars_mem, Submodule.mem_one]
    rfl
  have hx : (integralBasis L).traceDual j ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 L) L) := by
    rw [← Submodule.restrictScalars_mem ℤ, Submodule.traceDual_span_of_basis ℤ _ _ h1]
    exact Submodule.subset_span ⟨j, rfl⟩
  have := isIntegral_discr_mul_of_mem_traceDual (A := ℤ) (K := ℚ) (1 : Submodule (𝓞 L) L) hb
    (Submodule.mem_one.mpr ⟨1, map_one _⟩) hx
  convert this using 2
  rw [← coe_discr, Rat.smul_one_eq_cast, Rat.cast_intCast]

end TraceDualSpanOfBasisIsIntegralTheory

open TraceDualSpanOfBasisIsIntegralTheory

public theorem integralBasisAlgebraMap : GroundNumberFieldCondition_23 := by
  intro _ L _
  classical
  let b := integralBasis L
  refine ⟨_, inferInstance, fun j => algebraMap L Dual.AlgebraicClosureCarrier (b j), fun j => algebraMap L Dual.AlgebraicClosureCarrier (b.traceDual j), ?_, ?_, ?_⟩
  · intro j
    refine ⟨(b j).2, ?_, ?_⟩
    · rw [integralBasis_apply]
      exact (RingOfIntegers.isIntegral_coe _).algebraMap
    · have h := (isIntegralDiscr_2 L j).algebraMap (B := Dual.AlgebraicClosureCarrier)
      rw [map_mul, map_intCast] at h
      rcases Int.natAbs_eq (discr L) with hd | hd
      · rwa [hd, Int.cast_natCast] at h
      · rw [hd, Int.cast_neg, Int.cast_natCast, neg_mul] at h
        simpa using h.neg
  · apply (algebraMap Dual.AlgebraicClosureCarrier ℂ).injective
    have h := integralBasisIdentity L (algebraMapIdentity L).toRatAlgHom (algebraMapIdentity L).toRatAlgHom
    simpa [b] using h
  · intro σ hσ
    have hNeInProof : ((σ : ℂ →+* ℂ).comp (algebraMapIdentity L)).toRatAlgHom ≠ (algebraMapIdentity L).toRatAlgHom := by
      intro h
      exact hσ fun c => DFunLike.congr_fun h c
    have h := integralBasisIdentity L (algebraMapIdentity L).toRatAlgHom ((σ : ℂ →+* ℂ).comp (algebraMapIdentity L)).toRatAlgHom
    simpa [b, hNeInProof] using h

end Arithmetic.AbelianHeights.RelativeForm
