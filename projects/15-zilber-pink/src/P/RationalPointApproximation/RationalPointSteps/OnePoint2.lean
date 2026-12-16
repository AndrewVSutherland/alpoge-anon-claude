module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.RationalPointApproximation.RationalPointSteps.OnePoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AlgebraMapInjectiveElimSomeTheory

open Classical in
def onePoint_15 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem supportMonomialEqZero {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (BinaryForms.homogeneousCoords (onePoint_15 f g)).1 + f (g 0 1) * (BinaryForms.homogeneousCoords (onePoint_15 f g)).2 = 0 := by
  unfold onePoint_15
  split_ifs with h
  · simp [BinaryForms.homogeneousCoords, h]
  · simp only [BinaryForms.homogeneousCoords, OnePoint.elim_some]
    field_simp
    ring

theorem mulEqZero_38 {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra hNeInProof
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left hNeInProof
  · exact (mul_eq_zero.1 h2).resolve_left hNeInProof

theorem injectiveGtOnePoint_2 {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) :
    Function.Injective fun v => onePoint_15 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) := by
  intro v v' hvv
  by_contra hNeInProof
  apply hap hNeInProof
  have hw := supportMonomialEqZero (algebraMap (𝓞 L) L) (existsIsUnitFactorial v')
  rw [← show onePoint_15 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v) = onePoint_15 (algebraMap (𝓞 L) L) (existsIsUnitFactorial v') from hvv] at hw
  have := mulEqZero_38 (algebraMap (𝓞 L) L) (BinaryForms.valueNeZero_4 _) (supportMonomialEqZero _ (existsIsUnitFactorial v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end AlgebraMapInjectiveElimSomeTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
