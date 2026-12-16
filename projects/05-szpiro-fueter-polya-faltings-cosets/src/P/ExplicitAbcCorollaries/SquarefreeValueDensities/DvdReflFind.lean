module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries

theorem dvdReflFind : PrimeFactorsCondition := by
  intro d Y Z hY differentiableOnBall_3 hZImpl
  have hd0Impl : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, differentiableOnBall_3⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, hDifferentiableOnIdentity⟩ := Nat.find_spec hex
  rw [← he] at hed hDifferentiableOnIdentity
  refine ⟨e, hed, hDifferentiableOnIdentity, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have realInProof_45 : p ≤ Z :=
    hZImpl p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, hd0Impl⟩)
  have hNatDegreeStrictBound : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have hValuationEqBy_19 : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have hPowBound_79 : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ hValuationEqBy_19) ⟨hNatDegreeStrictBound, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul hPowBound_79 realInProof_45

end Arithmetic.PolynomialAbcCorollaries
