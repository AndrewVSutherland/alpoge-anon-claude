import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valuationLtOne_2 T l ≤ valuationLtOne_2 T' l := by
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem submoduleDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleDep_4 dep K y ω θ ≤ submoduleDep_4 dep K y ω' θ :=
  fun _ hQ => depIffSupport_5.2 fun a ha => lt_of_lt_of_le (depIffSupport_5.1 hQ a ha) (supportIdentitySumLeSumLe h a)

theorem submoduleDepIdentity_3 [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    submoduleDep_4 dep K (wittVector_2 p K y) (valuationLtOne_2 T) θ = submoduleDep_4 dep K (wittVector_2 p K y') (valuationLtOne_2 T) θ := by
  refine depIdentity_11 fun l hl => wittVectorIdentity_5 ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [valuationLtOne_2, h'])
  exact h l hT
end

theorem depInProof_27 : PrimeDepCondition_5 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submoduleDepIdentity_3 h]
  exact submoduleDepBound_6 (unfoldExactsLe hT)

end Arithmetic.ConstantTuple
