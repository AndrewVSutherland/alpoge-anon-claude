import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_4

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valuationLtOne_2 T l ≤ valuationLtOne_2 T' l := by
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem submoduleDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleDep_4 dep K y ω θ ≤ submoduleDep_4 dep K y ω' θ :=
  fun _ hQ => depIffSupport_5.2 fun a ha => lt_of_lt_of_le (depIffSupport_5.1 hQ a ha) (supportIdentitySumLeSumLe h a)

theorem submoduleDepIdentity [Fintype ι] {dep : ι → ℕ} {y y' : Pt p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    submoduleDep_4 dep K y (valuationLtOne_2 T) θ = submoduleDep_4 dep K y' (valuationLtOne_2 T) θ := by
  refine depIdentity_11 fun l hl => DepWittVectorTheory.wittVectorIffCoeff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [valuationLtOne_2, h'])

end PrimeDepCondition_4

open PrimeDepCondition_4 in
theorem depInProof_46 : PrimeDepCondition_4 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submoduleDepIdentity h]
  exact submoduleDepBound_6 (unfoldExactsLe hT)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
