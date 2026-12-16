module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace Corollaries


theorem spectralNormIdentity {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {hKEquiv : K ≃+* K} (hiso : ∀ x, ‖hKEquiv x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (hKEquiv x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (hKEquiv : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have hminImpl := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← hminImpl]
  unfold spectralValue
  congr 1
  funext n
  have hdegImpl : (Polynomial.map (hKEquiv : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (hKEquiv : K →+* K)) hKEquiv.injective _
  simp only [spectralValueTerms, hdegImpl, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end Corollaries
