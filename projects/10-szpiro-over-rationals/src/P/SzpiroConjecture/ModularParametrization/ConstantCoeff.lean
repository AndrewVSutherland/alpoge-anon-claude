module

public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

@[expose] public section

namespace Corollaries

open PowerSeries

private def lamSubmodule_6 {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ lamSubmodule : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * lamSubmodule) * ((u₀ - q₁ * lamSubmodule) * u₀ - u₁ * (-q₀ * lamSubmodule)) -
    (u₁ - q₂ * lamSubmodule) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * lamSubmodule) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * lamSubmodule)) +
    lamSubmodule * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * lamSubmodule) * (-q₀ * lamSubmodule) -
      (u₀ - q₁ * lamSubmodule) * (-q₀ * u₁ + q₀ * q₂ * lamSubmodule))

private theorem lamSubmoduleIdentity_4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ lamSubmodule : R) :
    f (lamSubmodule_6 q₀ q₁ q₂ u₀ u₁ lamSubmodule) =
      lamSubmodule_6 (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f lamSubmodule) := by
  simp only [lamSubmodule_6, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem lamSubmoduleEqPow_2 {R : Type*} [CommRing R] (u₀ u₁ lamSubmodule : R) :
    lamSubmodule_6 0 0 0 u₀ u₁ lamSubmodule = u₀ ^ 3 := by
  simp only [lamSubmodule_6]; ring

private theorem lamSubmoduleEqZero {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ lamSubmodule : R)
    (h₂ : c * (d₁ + d₂ + d₃) - lamSubmodule * l' * (t₁ + t₂ + t₃) - (lamSubmodule * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      lamSubmodule * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - lamSubmodule * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    lamSubmodule_6 (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ lamSubmodule *
      (c * (d₁ * (u₀ + u₁ * t₂ + lamSubmodule * t₂ ^ 2) * (u₀ + u₁ * t₃ + lamSubmodule * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + lamSubmodule * t₁ ^ 2) * (u₀ + u₁ * t₃ + lamSubmodule * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + lamSubmodule * t₁ ^ 2) * (u₀ + u₁ * t₂ + lamSubmodule * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + lamSubmodule * t₁ ^ 2) * (u₀ + u₁ * t₂ + lamSubmodule * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + lamSubmodule * t₃ ^ 2) with hres
  simp only [lamSubmodule_6]
  linear_combination
    (res * ((u₀ - q₁ * lamSubmodule) * u₀ - u₁ * (-q₀ * lamSubmodule))) * h₂ +
    (res * -((u₁ - q₂ * lamSubmodule) * u₀ - lamSubmodule * (-q₀ * lamSubmodule))) * h₁ +
    (res * ((u₁ - q₂ * lamSubmodule) * u₁ - lamSubmodule * (u₀ - q₁ * lamSubmodule))) * h₀

private theorem derivativeIdentity_21 {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem derivativeIdentity_31 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem derivativeIdentity_37 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem derivativeEqZero_10 {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem derivativeEqZero_13 {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem constantCoeffInProof_2 : WeierstrassCurveCondition_3 := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, hAlgebraMapNeZero, hPl, hQl, toBlocksInProof_2, hV₂, hV₁, locInl⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have hn0Impl : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, hAlgebraMapNeZero] using h.symm
  obtain ⟨u₀, minimalPeriodInProof⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨lamSubmodule, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      corollariesInProof_45 W R = u₀ + u₁ * R.1 + lamSubmodule * R.1 ^ 2 := by
    intro R hR
    rw [corollariesInProof_45, hR, minimalPeriodInProof, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, ConstantCoeffCondition W R → IsUnit (corollariesInProof_45 W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [corollariesInProof_45, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [hAlgebraMapNeZero]
  have hdetImpl : IsUnit (lamSubmodule_6 (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ lamSubmodule) := by
    rw [isUnit_iff_constantCoeff, lamSubmoduleIdentity_4]
    simp [hP.1, hQ.1, hS.1, minimalPeriodInProof, hn0Impl, lamSubmoduleEqPow_2]
  have hDerivativeIdentity_28 := congrArg (fun f => derivative f) hV₂
  have hDerivativeIdentity_21 := congrArg (fun f => derivative f) hV₁
  have hDerivativeIdentity_24 := congrArg (fun f => derivative f) locInl
  simp only [derivativeIdentity_21, derivativeIdentity_31, derivativeIdentity_37, map_add, map_sub, map_neg,
    derivative_C, derivativeEqZero_10, derivativeEqZero_13, derivative_one] at hDerivativeIdentity_28 hDerivativeIdentity_21 hDerivativeIdentity_24
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      lamSubmodule * derivative l * (P.1 + Q.1 + S.1) - (lamSubmodule * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination hDerivativeIdentity_28
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + lamSubmodule * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, minimalPeriodInProof, hu₁, hu₂]; linear_combination hDerivativeIdentity_21
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - lamSubmodule * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, minimalPeriodInProof, hu₂]; linear_combination hDerivativeIdentity_24
  have hsum := lamSubmoduleEqZero P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ lamSubmodule h₂ h₁ h₀
  rw [hdetImpl.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have hAsIdealIff := hunit P hP
  have hAevalEqZero_3 := hunit Q hQ
  rw [hU P hPl] at hAsIdealIff
  rw [hU Q hQl] at hAevalEqZero_3
  rw [hU S toBlocksInProof_2]
  apply (hAsIdealIff.mul hAevalEqZero_3).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + lamSubmodule * Q.1 ^ 2) * (u₀ + u₁ * S.1 + lamSubmodule * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + lamSubmodule * P.1 ^ 2) * (u₀ + u₁ * S.1 + lamSubmodule * S.1 ^ 2)) * e₂ - hsum

end Corollaries
