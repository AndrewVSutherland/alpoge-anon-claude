import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V.DerivativePowSuccSeparableXSubCTheory

open Polynomial IsogenyEstimates

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof]

local notation "φ" => algebraMap submoduleInProof[X] (RatFunc submoduleInProof)

theorem algebraMapIdentity_85 (p q : submoduleInProof[X]) (hq : q ≠ 0) :
    ratFuncSubmodule_3 (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc submoduleInProof := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective submoduleInProof)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective submoduleInProof)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective submoduleInProof
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold ratFuncSubmodule_3
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem valueNeZero_338 (l : submoduleInProof) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : submoduleInProof)

end

end IsogenyEstimates.V.DerivativePowSuccSeparableXSubCTheory

namespace IsogenyEstimates.V

open Polynomial IsogenyEstimates IsogenyEstimates.V.DerivativePowSuccSeparableXSubCTheory

theorem submoduleAlgebraMap : SubmoduleCharZeroCondition_25 := by
  intro submoduleInProof _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : submoduleInProof[X], d ≠ 0 ∧
      ξ = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) n / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective submoduleInProof
  have hd' : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (valueNeZero_338 l)
  have hq : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) n / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) d /
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) =
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) n / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (d * f l) := by
    rw [map_mul, div_div]
  unfold ratFuncSubmodule_4 M
  rw [hq, algebraMapIdentity_85 _ _ hd, algebraMapIdentity_85 _ _ (mul_ne_zero hd (valueNeZero_338 l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end IsogenyEstimates.V

namespace IsogenyEstimates.V.DerivativePowSuccSeparableXSubCTheory

open Polynomial IsogenyEstimates

noncomputable section

variable {submoduleInProof : Type} [Field submoduleInProof]

theorem squarefreeInProof_4 (l : submoduleInProof) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hAlgebraMapNeZero.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hl1Impl.symm).isUnit

theorem bEqOne_2 [CharZero submoduleInProof] (l : submoduleInProof) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (A B γ : submoduleInProof[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra hNeInProof
  have hBuImpl : ¬ IsUnit B := fun h => hNeInProof (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, coeffInProof_55⟩ := WfDvdMonoid.exists_irreducible_factor hBuImpl hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨B1Impl, hBeq, hOneLeIffNeZeroIdentity_3⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hBeq
    exact hOneLeIffNeZeroIdentity_3 (hBeq ▸ coeffInProof_55)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at hBeq
  have hdB : derivative B =
      C ((j : submoduleInProof) + 1) * q ^ j * derivative q * B1Impl + q ^ (j + 1) * derivative B1Impl := by
    rw [hBeq, derivative_mul, derivative_pow_succ]
  have hqjImpl : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hAuxBnd : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h coeffInProof_55)
  have factorizationIdentity_2 : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have mulIdentityNatAbs_2 : ∀ c : submoduleInProof, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have SubDegCondition := I
  rw [hdB, hBeq] at SubDegCondition
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : submoduleInProof) + 1) * derivative q * B1Impl) =
        q ^ j * (q * (derivative (f l) * A * B1Impl + 2 * f l * derivative A * B1Impl -
          γ * q ^ (j + 1) * B1Impl ^ 2 - 2 * f l * A * derivative B1Impl)) := by
      linear_combination (-1 : submoduleInProof[X]) * SubDegCondition
    have h := mul_left_cancel₀ hqjImpl key
    have hd : q ∣ 2 * f l * A * C ((j : submoduleInProof) + 1) * derivative q * B1Impl := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (mulIdentityNatAbs_2 2 two_ne_zero (by rw [show (C 2 : submoduleInProof[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 hAuxBnd
        · exact absurd h3 (mulIdentityNatAbs_2 _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 factorizationIdentity_2
    · exact absurd h1 hOneLeIffNeZeroIdentity_3
  obtain ⟨f1, hf1⟩ := s1
  have subringIdentity_10 : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (squarefreeInProof_4 l hAlgebraMapNeZero hl1Impl q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at SubDegCondition
  have key2Impl : q ^ (j + 1) * (A * B1Impl * f1 * derivative q * (2 * C ((j : submoduleInProof) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * B1Impl + 2 * f1 * derivative A * B1Impl -
        2 * f1 * A * derivative B1Impl - γ * q ^ j * B1Impl ^ 2)) := by
    linear_combination (-1 : submoduleInProof[X]) * SubDegCondition
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) key2Impl
  have hd : q ∣ A * B1Impl * f1 * derivative q * (2 * C ((j : submoduleInProof) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : submoduleInProof) + 1) - 1 : submoduleInProof[X]) = C (((2 * j + 1 : ℕ) : submoduleInProof)) := by
    have e1 : (((2 * j + 1 : ℕ) : submoduleInProof)) = 2 * ((j : submoduleInProof) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact hAuxBnd h4
        · exact hOneLeIffNeZeroIdentity_3 h4
      · exact subringIdentity_10 h3
    · exact factorizationIdentity_2 h2
  · exact mulIdentityNatAbs_2 _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem aEqZero_26 [CharZero submoduleInProof] (l : submoduleInProof) (A : submoduleInProof[X]) (α β : submoduleInProof)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have z1Impl : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have z2Impl : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have powMemAddSubmonoid : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have finCasesExacts : (X : submoduleInProof[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts] at e
  have hNeInProof : ((2 * m + 3 : ℕ) : submoduleInProof) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply hNeInProof
  have : A.coeff m * ((2 * m + 3 : ℕ) : submoduleInProof) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end IsogenyEstimates.V.DerivativePowSuccSeparableXSubCTheory

namespace IsogenyEstimates.V

open Polynomial IsogenyEstimates IsogenyEstimates.V.DerivativePowSuccSeparableXSubCTheory

theorem submoduleMonic : SubmoduleCharZeroCondition_18 := by
  intro submoduleInProof _ _ l hAlgebraMapNeZero hl1Impl z α β hz
  obtain ⟨A, B, hMatrixBound_2, hcop, rfl⟩ : ∃ A B : submoduleInProof[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) A / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective submoduleInProof
  have hB0 := hMatrixBound_2.ne_zero
  have hB' : algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [algebraMapIdentity_85 _ _ hB0] at hz
    calc _ = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B ^ 2 *
          (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (f l)) *
            (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) A / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B) +
          2 * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) *
            (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative A * B - A * derivative B) /
              algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := bEqOne_2 l hAlgebraMapNeZero hl1Impl A B _ hMatrixBound_2 hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := aEqZero_26 l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end IsogenyEstimates.V
