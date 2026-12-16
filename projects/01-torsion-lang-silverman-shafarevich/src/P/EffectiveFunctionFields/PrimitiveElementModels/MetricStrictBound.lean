module
public import P.EffectiveFunctionFields.PrimitiveElementModels.Order

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm

namespace MinimalPrimTheory

theorem genEqMinpoly {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    [IsAlgClosed E] [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) (h : E → E) :
    ∏ σ : L →ₐ[F] E, h (σ pb.gen) = (((minpoly F pb.gen).aroots E).map h).prod := by
  classical
  have hRootEqBy : ((minpoly F pb.gen).aroots E).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have hprodImpl : (((minpoly F pb.gen).aroots E).map h).prod = ∏ y ∈ ((minpoly F pb.gen).aroots E).toFinset, h y := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hRootEqBy.dedup]
  rw [hprodImpl, Finset.prod_subtype ((minpoly F pb.gen).aroots E).toFinset (p := fun y => y ∈ (minpoly F pb.gen).aroots E)
      (fun y => Multiset.mem_toFinset) h]
  exact Fintype.prod_equiv pb.liftEquiv' _ _ fun σ => rfl

theorem normEqMinpoly {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    Algebra.norm F (Polynomial.aeval pb.gen (minpoly F pb.gen).derivative) =
      (minpoly F pb.gen).resultant (minpoly F pb.gen).derivative pb.dim (pb.dim - 1) := by
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  have hmonImpl := (minpoly.monic pb.isIntegral_gen).map (algebraMap F E)
  have hdegImpl : ((minpoly F pb.gen).map (algebraMap F E)).natDegree = pb.dim := by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map, pb.natDegree_minpoly]
  have coeffInProof_54 : ((minpoly F pb.gen).map (algebraMap F E)).derivative.natDegree ≤ pb.dim - 1 := by
    rw [← hdegImpl]; exact Polynomial.natDegree_derivative_le _
  rw [Algebra.norm_eq_prod_embeddings F E, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← hdegImpl,
    Polynomial.resultant_eq_prod_eval _ _ _ (hdegImpl ▸ coeffInProof_54) (IsAlgClosed.splits _), hmonImpl.leadingCoeff, one_pow,
    one_mul, ← genEqMinpoly pb]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Polynomial.aeval_algHom_apply, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

end MinimalPrimTheory

open MinimalPrimTheory

variable {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ModelInProof
variable (M : ModelInProof g w)

attribute [local instance] mvPolynomialDim fractionRingMvPolynomial_3

def metricStrictBound : MvPolynomial (Fin M.dim) ℤ :=
  M.minimal.resultant (Polynomial.derivative M.minimal) M.minimal.natDegree (M.minimal.natDegree - 1)

theorem minpolyEqMinimal : minpoly (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasisFractionRing.gen =
    M.minimal.map ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))).comp
      (map (algebraMap ℤ ℚ))) := by
  rw [genIdentity_13, minpoly.isIntegrallyClosed_eq_field_fractions' _ M.isIntegralMvPolynomial_4, minpolyIdentity_8,
    polynomialMvPolynomial_52, Polynomial.map_map]

theorem discrEqFinrank : Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasisFractionRing.basis =
    (-1) ^ (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
      (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2) *
      algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
        (map (algebraMap ℤ ℚ) M.metricStrictBound) := by
  rw [Algebra.discr_powerBasis_eq_norm, normEqMinpoly, minpolyEqMinimal,
    Polynomial.derivative_map, Polynomial.resultant_map_map, dimEqMinimal]
  rfl

theorem aevalNeZero_3 : M.metricStrictBound ≠ 0 := by
  intro h
  have h1 := Algebra.discr_not_zero_of_basis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasisFractionRing.basis
  rw [discrEqFinrank, h, map_zero, map_zero, mul_zero] at h1
  exact h1 rfl

theorem algebraMapMemOrder {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    map (algebraMap ℤ ℚ) M.metricStrictBound • x ∈ M.order := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (R := MvPolynomial (Fin M.dim) ℚ) (B := M.powerBasisFractionRing) (by rw [genIdentity_13]; exact M.isIntegralMvPolynomial_4) hx
  rw [genIdentity_13] at h
  set e := Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) *
    (Module.finrank (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) - 1) / 2
  have key : map (algebraMap ℤ ℚ) M.metricStrictBound • x = ((-1) ^ e : MvPolynomial (Fin M.dim) ℚ) •
      (Algebra.discr (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.powerBasisFractionRing.basis • x) := by
    rw [discrEqFinrank]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ)
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w), map_mul, map_pow, map_neg, map_one]
    have h2 : ((-1 : gen w) ^ e) * ((-1) ^ e) = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  rw [key]
  exact Subalgebra.smul_mem _ h _

end ModelInProof
end Arithmetic.EffectiveAlgebra
