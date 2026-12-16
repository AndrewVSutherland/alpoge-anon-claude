module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Dual MvPolynomial

namespace EqXAddCOfDegreeEqOneAevalAddTheory

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem algebraMapIdentity_19 (σ : ℂ ≃+* ℂ) (x : AlgebraicClosureCarrier) :
    ∃ c : AlgebraicClosureCarrier, algebraMap AlgebraicClosureCarrier ℂ c = σ (algebraMap AlgebraicClosureCarrier ℂ x) := by
  set z := σ (algebraMap AlgebraicClosureCarrier ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral AlgebraicClosureCarrier z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ AlgebraicClosureCarrier ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly AlgebraicClosureCarrier z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly AlgebraicClosureCarrier z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly AlgebraicClosureCarrier z) = 0 := minpoly.aeval AlgebraicClosureCarrier z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly AlgebraicClosureCarrier z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end EqXAddCOfDegreeEqOneAevalAddTheory

public theorem hcAlgebraMap_2 : FormKerGtLatticeFormData := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => EqXAddCOfDegreeEqOneAevalAddTheory.algebraMapIdentity_19 (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => EqXAddCOfDegreeEqOneAevalAddTheory.algebraMapIdentity_19 (τ r) (θ' j)
  have hSpanGtWithLp : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap AlgebraicClosureCarrier ℂ).injective
    have hsum : algebraMap AlgebraicClosureCarrier ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * algebraMap AlgebraicClosureCarrier ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) AlgebraicClosureCarrier := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] MvPolynomial (R × I) AlgebraicClosureCarrier :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id AlgebraicClosureCarrier _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hSpanGtWithLp]
    simp
  have hY : AlgebraicIndependent AlgebraicClosureCarrier Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have hmapImpl := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert hmapImpl using 1
  ext a
  simp [Y, map_sum, hc]

end Arithmetic.AbelianHeights.RelativeForm
