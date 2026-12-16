import P.NumberFieldHouses.FixedDegreeWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier maximalIdealIdentity)

namespace PrimeCharPCondition_54

private theorem depBound_23 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    submoduleDep_3 p dep K 1 t ≤ submoduleDep_3 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem depBound_11 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    submoduleDep p dep K 1 k ≤ submoduleDep p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem submoduleMapMonoLe_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : Pt p κ (MatrixCoeffCarrier K n ι)) :
    maximalIdealIdentity p K n t k r ≤ maximalIdealIdentity p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (depBound_23 ht) (depBound_11 (by exact_mod_cast hk)))

end PrimeCharPCondition_54

open PrimeCharPCondition_54 in
theorem mulLeMulDepBound : PrimeCharPCondition_54 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (submoduleMapMonoLe_3 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (depBound_11 (by exact_mod_cast hk)) hQ⟩

end Arithmetic.FixedDegree
