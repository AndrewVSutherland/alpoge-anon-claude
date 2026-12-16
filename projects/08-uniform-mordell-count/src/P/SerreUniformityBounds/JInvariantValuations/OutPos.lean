module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3

public section

namespace Arithmetic.Variants.ModularFormHeights

open Polynomial NumberField IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra

namespace NumberFieldPrimeCondition_29

theorem differentIdealMembership {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) (hp : 0 < p) (ζ : 𝓞 L) (hpowImpl : ζ ^ p = 1)
    (hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤) :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hint : IsIntegral (𝓞 F) ζ := Algebra.IsIntegral.isIntegral ζ
  have oneLeExpExp : aeval ζ (X ^ p - 1 : (𝓞 F)[X]) = 0 := by simp [hpowImpl]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint oneLeExpExp
  have hderImpl := congrArg (fun q => aeval ζ (derivative q)) hg
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at hderImpl
  have hmem : aeval ζ (derivative (minpoly (𝓞 F) ζ)) * aeval ζ g ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 F) F L ζ hadj)
  rw [← hderImpl] at hmem
  have hp1 : ζ ^ (p - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp, hpowImpl]
  have := Ideal.mul_mem_right ζ _ hmem
  simpa [mul_assoc, hp1] using this

end NumberFieldPrimeCondition_29

theorem outPos : NumberFieldPrimeCondition_29 := by
  intro F L _ _ _ _ _ p hp hcyc v w hwv hvImpl
  have hpos : 0 < p := hp.out.pos
  have : NeZero p := ⟨hpos.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  let ζ : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hpos⟩
  have hpowImpl : ζ ^ p = 1 := by
    ext
    simp only [map_pow, map_one]
    exact hζ.pow_eq_one
  have hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hmem := NumberFieldPrimeCondition_29.differentIdealMembership p hpos ζ hpowImpl hadj
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    by_contra isDedekindDomainHeightOneSpectrum_8
    have hdvd := (dvd_differentIdeal_iff (P := w.asIdeal)).mpr isDedekindDomainHeightOneSpectrum_8
    have hw : algebraMap (𝓞 F) (𝓞 L) (p : 𝓞 F) ∈ w.asIdeal := by
      rw [map_natCast]
      exact Ideal.dvd_iff_le.mp hdvd hmem
    have hv' : (p : 𝓞 F) ∈ v.asIdeal := by
      rw [← hwv]
      exact hw
    have hlt := (v.valuation_lt_one_iff_mem (K := F) (p : 𝓞 F)).mpr hv'
    simp [hvImpl] at hlt
  exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 F)

end Arithmetic.Variants.ModularFormHeights
