import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.UnfoldIsSeparable

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V.RatFuncAlgebraMapNeZeroTheory

open Polynomial

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof]

theorem algebraMapEqAdd_5 (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := IsogenyEstimates.G.unfoldFormallyEtale R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem submoduleEqAdd_7 (D : Derivation ℤ submoduleInProof[X] submoduleInProof[X]) :
    ∃ φ : RatFunc submoduleInProof →+ RatFunc submoduleInProof,
      (∀ a : submoduleInProof[X], φ (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) a) = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (D a)) ∧
      ∀ x y : RatFunc submoduleInProof, φ (x * y) = x * φ y + y * φ x :=
  @algebraMapEqAdd_5 ℤ submoduleInProof[X] (RatFunc submoduleInProof) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors submoduleInProof[X]) _ D

def derivationRatFunc_3 (φ : RatFunc submoduleInProof →+ RatFunc submoduleInProof) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc submoduleInProof) (RatFunc submoduleInProof) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def derivationRatFunc_2 : Derivation ℤ (RatFunc submoduleInProof) (RatFunc submoduleInProof) :=
  derivationRatFunc_3 (submoduleEqAdd_7 ((derivative' (R := submoduleInProof)).restrictScalars ℤ)).choose
    (submoduleEqAdd_7 ((derivative' (R := submoduleInProof)).restrictScalars ℤ)).choose_spec.2

theorem algebraMapIdentity_229 (p : submoduleInProof[X]) :
    derivationRatFunc_2 (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p) = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative p) :=
  (submoduleEqAdd_7 ((derivative' (R := submoduleInProof)).restrictScalars ℤ)).choose_spec.1 p

def derivationSubmodule (δ : Derivation ℤ submoduleInProof submoduleInProof) : Derivation ℤ submoduleInProof[X] submoduleInProof[X] :=
  @Differential.mapCoeffs submoduleInProof _ ⟨δ⟩

theorem derivationSubmoduleEqCoeff (δ : Derivation ℤ submoduleInProof submoduleInProof) (p : submoduleInProof[X]) (i : ℕ) :
    (derivationSubmodule δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs submoduleInProof _ ⟨δ⟩ p i

def existsFderivContDiff (δ : Derivation ℤ submoduleInProof submoduleInProof) : Derivation ℤ (RatFunc submoduleInProof) (RatFunc submoduleInProof) :=
  derivationRatFunc_3 (submoduleEqAdd_7 (derivationSubmodule δ)).choose (submoduleEqAdd_7 (derivationSubmodule δ)).choose_spec.2

theorem algebraMapIdentity_556 (δ : Derivation ℤ submoduleInProof submoduleInProof) (p : submoduleInProof[X]) :
    existsFderivContDiff δ (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p) = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivationSubmodule δ p) :=
  (submoduleEqAdd_7 (derivationSubmodule δ)).choose_spec.1 p

theorem algebraMapIdentity_147 (c : submoduleInProof) :
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (Polynomial.C c) = algebraMap submoduleInProof (RatFunc submoduleInProof) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem ratFuncEqOne_3 : derivationRatFunc_2 (RatFunc.X : RatFunc submoduleInProof) = 1 := by
  rw [← RatFunc.algebraMap_X, algebraMapIdentity_229, derivative_X, map_one]

theorem algebraMapEqZero_14 (c : submoduleInProof) : derivationRatFunc_2 (algebraMap submoduleInProof (RatFunc submoduleInProof) c) = 0 := by
  rw [← algebraMapIdentity_147, algebraMapIdentity_229, derivative_C, map_zero]

theorem ratFuncEqZero_2 (δ : Derivation ℤ submoduleInProof submoduleInProof) : existsFderivContDiff δ (RatFunc.X : RatFunc submoduleInProof) = 0 := by
  have h : derivationSubmodule δ (X : submoduleInProof[X]) = 0 := by
    ext i; rw [derivationSubmoduleEqCoeff, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, algebraMapIdentity_556, h, map_zero]

theorem algebraMapIdentity_255 (δ : Derivation ℤ submoduleInProof submoduleInProof) (c : submoduleInProof) :
    existsFderivContDiff δ (algebraMap submoduleInProof (RatFunc submoduleInProof) c) = algebraMap submoduleInProof (RatFunc submoduleInProof) (δ c) := by
  have h : derivationSubmodule δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [derivationSubmoduleEqCoeff, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← algebraMapIdentity_147, algebraMapIdentity_556, h, algebraMapIdentity_147]

theorem derivativeEqDerivationSubmodule (δ : Derivation ℤ submoduleInProof submoduleInProof) (p : submoduleInProof[X]) :
    derivative (derivationSubmodule δ p) = derivationSubmodule δ (derivative p) := by
  ext i
  rw [coeff_derivative, derivationSubmoduleEqCoeff, derivationSubmoduleEqCoeff, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : submoduleInProof) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem specIdentity_2 (δ : Derivation ℤ submoduleInProof submoduleInProof) (z : RatFunc submoduleInProof) : derivationRatFunc_2 (existsFderivContDiff δ z) = existsFderivContDiff δ (derivationRatFunc_2 z) := by
  have hC : ∀ a b : RatFunc submoduleInProof, derivationRatFunc_2 (existsFderivContDiff δ (a * b)) - existsFderivContDiff δ (derivationRatFunc_2 (a * b)) =
      a * (derivationRatFunc_2 (existsFderivContDiff δ b) - existsFderivContDiff δ (derivationRatFunc_2 b)) + b * (derivationRatFunc_2 (existsFderivContDiff δ a) - existsFderivContDiff δ (derivationRatFunc_2 a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : submoduleInProof[X], derivationRatFunc_2 (existsFderivContDiff δ (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p)) -
      existsFderivContDiff δ (derivationRatFunc_2 (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) p)) = 0 := by
    intro p
    rw [algebraMapIdentity_556, algebraMapIdentity_229, algebraMapIdentity_229, algebraMapIdentity_556, derivativeEqDerivationSubmodule, sub_self]
  have hd : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.num = z * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem algebraMapSubmoduleEq (z : RatFunc submoduleInProof) : IsogenyEstimates.ratFuncSubmodule_3 z = derivationRatFunc_2 z := by
  have hd : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.num = z * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg derivationRatFunc_2 hz
  rw [Derivation.leibniz, algebraMapIdentity_229, algebraMapIdentity_229, smul_eq_mul, smul_eq_mul] at h
  rw [IsogenyEstimates.ratFuncSubmodule_3, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom) * h -
    (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative z.denom)) * hz

theorem zEqAlgebraMap [CharZero submoduleInProof] (z : RatFunc submoduleInProof) (hz : derivationRatFunc_2 z = 0) :
    ∃ c : submoduleInProof, z = algebraMap submoduleInProof (RatFunc submoduleInProof) c := by
  by_cases hz0Impl : z = 0
  · exact ⟨0, by rw [hz0Impl, map_zero]⟩
  have hNumNeRatFunc : z.num ≠ 0 := fun h => hz0Impl (RatFunc.num_eq_zero_iff.mp h)
  rw [← algebraMapSubmoduleEq, IsogenyEstimates.ratFuncSubmodule_3, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective submoduleInProof)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have hDerivationEqAeval : derivative z.num = 0 := by
    by_contra hNeInProof
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd hNeInProof
    have hdegImpl : z.num.natDegree ≠ 0 := fun h0 => hNeInProof (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt hdegImpl) (not_lt.mpr hle)
  have hProdEqDerivation : derivative z.denom = 0 := by
    rw [hDerivationEqAeval, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hNumNeRatFunc
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero hDerivationEqAeval⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero hProdEqDerivation⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, algebraMapIdentity_147, algebraMapIdentity_147, map_div₀]

end

end IsogenyEstimates.V.RatFuncAlgebraMapNeZeroTheory
