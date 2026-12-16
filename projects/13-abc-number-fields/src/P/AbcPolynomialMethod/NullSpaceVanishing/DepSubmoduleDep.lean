import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrankLeDep {b : Submodule K (DualSubmoduleDepCarrier p dep K N)} {F : idealMvPowerSeries K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ submoduleDep_6 p dep K 1 θ, F * Q ∈ mvPolynomialIffAeval p dep K N b) :
    (Module.finrank K (submoduleDep_6 p dep K 1 θ) : ℝ) ≤
        finrankInProof (natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K z (valuationLtOne_2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valuationLtOne_2]
  have := finrankBound_25 (a := natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K z (valuationLtOne_2 Finset.univ) θ)) (b := b)
    (M := (submoduleDep_6 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depIdentity_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algebraicIndependentEqZero dep K z Q ∈ submoduleDep_7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMembership_16 (fun _ => zero_le_one) z hQ
      have h5 : algebraicIndependentEqZero dep K z Q = 0 := by
        by_contra h6Impl
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Impl
        exact lt_asymm (depIffSupport_5.1 h3 a ha) (depIffSupport_4.1 h4 a ha)
      have h7 := trdegIdentity_2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqAlgHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankInProof, le_sub_iff_add_le]
  exact_mod_cast this
end

end Arithmetic.ConstantTuple
