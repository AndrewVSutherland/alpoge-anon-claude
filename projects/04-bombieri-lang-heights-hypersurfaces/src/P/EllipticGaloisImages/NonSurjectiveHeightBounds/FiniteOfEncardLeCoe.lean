module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.ComputableFactorialCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open IsDedekindDomain NumberField Polynomial

theorem existsMaxDiscr (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ g, DiscrNatAbsCondition F S g :=
  ⟨max (discr F).natAbs (∏ v ∈ S, Ideal.absNorm v.asIdeal),
    (le_max_left _ _).trans Nat.lt_two_pow_self.le, (le_max_right _ _).trans Nat.lt_two_pow_self.le⟩

theorem natDegreeLinearLeCoeff : PolynomialNatDegreeCondition_4 1 3 (2 / 3 : ℚ) := by
  refine ⟨C 3 * X + C (-2), fun h => ?_, natDegree_linear_le, fun i => ?_, ?_⟩
  · simpa using congrArg (fun P : ℤ[X] => P.coeff 0) h
  · rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num

theorem finiteOfEncardLeCoe {m : ℕ → ℕ → ℕ} (h : NumberFieldHeightOneSpectrum_33 m) :
    NumberFieldHeightOneSpectrum_82 := fun F _ _ S => by
  obtain ⟨g, hg⟩ := existsMaxDiscr F S
  exact Set.finite_of_encard_le_coe (h F S g hg)

end Corollaries.WeierstrassCurveBaseChangeTheory
