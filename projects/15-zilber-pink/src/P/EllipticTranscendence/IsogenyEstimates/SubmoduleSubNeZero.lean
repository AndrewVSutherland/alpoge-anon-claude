import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine2
import P.EllipticTranscendence.IsogenyEstimates.Term
import P.EllipticTranscendence.IsogenyEstimates.ExistsFderivContDiff
import P.EllipticTranscendence.IsogenyEstimates.Step

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V.RatFuncAlgebraMapNeZeroTheory

open Polynomial

noncomputable section

theorem submoduleSubNeZero (h2b : IsogenyEstimates.V.SubmoduleCharZeroCondition_10) (h5 : IsogenyEstimates.V.ContainsSpecialLinearCardCondition_6) : IsogenyEstimates.V.SubmoduleCharZeroCondition_19 := by
  intro submoduleInProof _ _ _ l hAlgebraMapNeZero hl1Impl C _ δ hδ
  have hLogEqLogNonneg_7 : l - 1 ≠ 0 := sub_ne_zero.mpr hl1Impl
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (IsogenyEstimates.valuationIdentity l C : submoduleInProof) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hD2Impl : IsogenyEstimates.Q l C ^ 3 - IsogenyEstimates.R l C ^ 2 ≠ 0 := by
    have h := h5 submoduleInProof l hAlgebraMapNeZero hl1Impl C
    simpa [IsogenyEstimates.HasDerivAtCondition_2, IsogenyEstimates.charpolyCarrier_4, IsogenyEstimates.charpolyCarrier_3, IsogenyEstimates.elimGt] using h
  have extInProof_16 : IsogenyEstimates.R l C ^ 2 - IsogenyEstimates.Q l C ^ 3 ≠ 0 := by
    intro h; apply hD2Impl; linear_combination -h
  have hMulIdentity_300 : 2 * IsogenyEstimates.a l * l * (l - 1) = 1 := by
    rw [IsogenyEstimates.a]; field_simp
  set k1Impl : submoduleInProof := (2 * IsogenyEstimates.R l C * δ (IsogenyEstimates.R l C) - 3 * IsogenyEstimates.Q l C ^ 2 * δ (IsogenyEstimates.Q l C)) /
    (6 * (IsogenyEstimates.R l C ^ 2 - IsogenyEstimates.Q l C ^ 3)) with ratFunc_99
  set k2Impl : submoduleInProof := (2 * IsogenyEstimates.Q l C * δ (IsogenyEstimates.R l C) - 3 * IsogenyEstimates.R l C * δ (IsogenyEstimates.Q l C)) /
    (6 * (IsogenyEstimates.R l C ^ 2 - IsogenyEstimates.Q l C ^ 3)) with ratFunc_95
  have hLogIdentity_18 : δ (IsogenyEstimates.Q l C) = 2 * IsogenyEstimates.Q l C * k1Impl - 2 * IsogenyEstimates.R l C * k2Impl := by
    rw [ratFunc_99, ratFunc_95]; field_simp; ring
  have hValueEqZero_15 : δ (IsogenyEstimates.R l C) = 3 * IsogenyEstimates.R l C * k1Impl - 3 * IsogenyEstimates.Q l C ^ 2 * k2Impl := by
    rw [ratFunc_99, ratFunc_95]; field_simp; ring
  set ι := algebraMap submoduleInProof (RatFunc submoduleInProof) with hι
  have hInjectiveEqIsFractionRing : Function.Injective ι := (algebraMap submoduleInProof (RatFunc submoduleInProof)).injective
  set x : RatFunc submoduleInProof := RatFunc.X with hxdef
  set F := algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (IsogenyEstimates.f l) with hArgIdentity
  set hcoordEach := algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (IsogenyEstimates.f l)) with hcoordEachAlgebraMap
  set X := IsogenyEstimates.V.ratFuncSubmodule_2 l C with hAlgebraMapEqEval
  set submoduleRatFunc := IsogenyEstimates.submoduleRatFunc l C with ratFunc_100
  set closedBallMembership : RatFunc submoduleInProof := ((IsogenyEstimates.valuationIdentity l C : ℕ) : RatFunc submoduleInProof) with ratFuncSubmodule_7
  have hRatFunc_8 : derivationRatFunc_2 x = 1 := ratFuncEqOne_3
  have hRatFunc_11 : existsFderivContDiff δ x = 0 := ratFuncEqZero_2 δ
  have hdc : ∀ c : submoduleInProof, derivationRatFunc_2 (ι c) = 0 := algebraMapEqZero_14
  have qIdentity : ∀ c : submoduleInProof, existsFderivContDiff δ (ι c) = ι (δ c) := algebraMapIdentity_255 δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [hArgIdentity, IsogenyEstimates.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, algebraMapIdentity_147]
  have hF1Impl : hcoordEach = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [hcoordEachAlgebraMap, ← algebraMapIdentity_229, ← hArgIdentity, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hRatFunc_8, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [IsogenyEstimates.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : submoduleInProof)
  have hM : ∀ z, IsogenyEstimates.M l z = hcoordEach * z + 2 * F * derivationRatFunc_2 z := by
    intro z; rw [IsogenyEstimates.M, algebraMapSubmoduleEq]
  have hV1 : X = x + ι (IsogenyEstimates.p l C) - (hcoordEach * submoduleRatFunc + 2 * F * derivationRatFunc_2 submoduleRatFunc) := by
    rw [← hM]; exact IsogenyEstimates.V.submoduleToFinset_2 submoduleInProof l C
  have hV2 : F * derivationRatFunc_2 X ^ 2 = closedBallMembership * (X ^ 3 - 3 * ι (IsogenyEstimates.Q l C) * X + 2 * ι (IsogenyEstimates.R l C)) := by
    have h := h2b submoduleInProof l hAlgebraMapNeZero hl1Impl C
    rw [IsogenyEstimates.submoduleEqPolynomial l C hn, algebraMapSubmoduleEq] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have hAddBound_20 : closedBallMembership = ι (IsogenyEstimates.valuationIdentity l C : submoduleInProof) := by rw [ratFuncSubmodule_7, map_natCast]
  have hRatFunc_4 : closedBallMembership ≠ 0 := by
    rw [hAddBound_20]; exact (map_ne_zero ι).mpr hn
  have hdn : derivationRatFunc_2 closedBallMembership = 0 := by rw [hAddBound_20]; exact hdc _
  have residueEqZero_2 : existsFderivContDiff δ closedBallMembership = 0 := by rw [hAddBound_20, qIdentity, Derivation.map_natCast, map_zero]
  have hOneIdentity_13 : existsFderivContDiff δ (ι l) = 1 := by rw [qIdentity, hδ, map_one]
  have ha : 2 * ι (IsogenyEstimates.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι hMulIdentity_300
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : derivationRatFunc_2 X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := zEqAlgebraMap X h0
    have lamInProof_80 : IsogenyEstimates.M l submoduleRatFunc = ι (IsogenyEstimates.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (IsogenyEstimates.V.submoduleMonic submoduleInProof l hAlgebraMapNeZero hl1Impl submoduleRatFunc _ _ lamInProof_80).2.2
    exact one_ne_zero this
  have heq' : existsFderivContDiff δ (ι (IsogenyEstimates.Q l C)) = 2 * ι (IsogenyEstimates.Q l C) * ι k1Impl - 2 * ι (IsogenyEstimates.R l C) * ι k2Impl := by
    rw [qIdentity, hLogIdentity_18]; simp only [map_sub, map_mul, map_ofNat]
  have hPowIdentity_355 : existsFderivContDiff δ (ι (IsogenyEstimates.R l C)) = 3 * ι (IsogenyEstimates.R l C) * ι k1Impl - 3 * ι (IsogenyEstimates.Q l C) ^ 2 * ι k2Impl := by
    rw [qIdentity, hValueEqZero_15]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := step1Impl derivationRatFunc_2 (existsFderivContDiff δ) x (ι l) (ι (IsogenyEstimates.p l C)) (ι (IsogenyEstimates.Q l C)) (ι (IsogenyEstimates.R l C)) closedBallMembership
    (ι (IsogenyEstimates.a l)) (ι k1Impl) (ι k2Impl) submoduleRatFunc X F hcoordEach ratFuncEqOne_3 (ratFuncEqZero_2 δ) (hdc _) hOneIdentity_13 (hdc _)
    heq' (hdc _) hPowIdentity_355 hdn residueEqZero_2 (hdc _) (hdc _) (hdc _)
    (specIdentity_2 δ) hF hF1Impl hV1 hV2 hX1 hF0 ha
  obtain ⟨z, ratFunc_83⟩ : ∃ z, z = (existsFderivContDiff δ X - (ι k2Impl * X ^ 2 + ι k1Impl * X - 2 * ι (IsogenyEstimates.Q l C) * ι k2Impl) +
      2 * ι (IsogenyEstimates.a l) * x * (x - 1) * derivationRatFunc_2 X - ι k2Impl * F * submoduleRatFunc * derivationRatFunc_2 X) / (derivationRatFunc_2 X * F) := ⟨_, rfl⟩
  rw [← ratFunc_83] at hs1
  have cardInProof_128 : IsogenyEstimates.M l z = ι (k1Impl - k2Impl * IsogenyEstimates.p l C - 2 * IsogenyEstimates.a l * l) + ι (2 * IsogenyEstimates.a l - k2Impl) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨hz0Impl, hα, hβ⟩ := IsogenyEstimates.V.submoduleMonic submoduleInProof l hAlgebraMapNeZero hl1Impl z _ _ cardInProof_128
  have hk2Impl : k2Impl = 2 * IsogenyEstimates.a l := by linear_combination -hβ
  have hk1Impl : k1Impl = 2 * IsogenyEstimates.a l * (IsogenyEstimates.p l C + l) := by linear_combination hα + IsogenyEstimates.p l C * hk2Impl
  have hη : existsFderivContDiff δ X = (2 * ι (IsogenyEstimates.a l) * X ^ 2 + 2 * ι (IsogenyEstimates.a l) * (ι (IsogenyEstimates.p l C) + ι l) * X -
      2 * ι (IsogenyEstimates.Q l C) * (2 * ι (IsogenyEstimates.a l))) - 2 * ι (IsogenyEstimates.a l) * x * (x - 1) * derivationRatFunc_2 X +
      2 * ι (IsogenyEstimates.a l) * F * submoduleRatFunc * derivationRatFunc_2 X := by
    have hMapMulIdentity_2 : ι k2Impl = 2 * ι (IsogenyEstimates.a l) := by rw [hk2Impl, map_mul, map_ofNat]
    have hk1' : ι k1Impl = 2 * ι (IsogenyEstimates.a l) * (ι (IsogenyEstimates.p l C) + ι l) := by
      rw [hk1Impl, map_mul, map_mul, map_add, map_ofNat]
    rw [hz0Impl, eq_comm, div_eq_zero_iff] at ratFunc_83
    rcases ratFunc_83 with h | h
    · rw [hk1', hMapMulIdentity_2] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have extInProof_17 := ofAddIdentity derivationRatFunc_2 (ι (IsogenyEstimates.Q l C)) (ι (IsogenyEstimates.R l C)) closedBallMembership X F hcoordEach
    (by rw [hArgIdentity, hcoordEachAlgebraMap, algebraMapIdentity_229]) (hdc _) (hdc _) hdn hV2 hX1
  have hs2Impl := step2Impl derivationRatFunc_2 (existsFderivContDiff δ) x (ι l) (ι (IsogenyEstimates.p l C)) (ι (IsogenyEstimates.Q l C)) closedBallMembership (ι (IsogenyEstimates.a l)) submoduleRatFunc X F hcoordEach
    ratFuncEqOne_3 (ratFuncEqZero_2 δ) (hdc _) hOneIdentity_13 hdn (hdc _) (hdc _) (specIdentity_2 δ) hF hF1Impl hV1 extInProof_17 hη hRatFunc_4 ha
  have hInlIdentity_3 := hs2Impl
  rw [← hM, qIdentity] at hInlIdentity_3
  have hRatFunc_2 : IsogenyEstimates.M l (existsFderivContDiff δ submoduleRatFunc + ι (IsogenyEstimates.a l) * (derivationRatFunc_2 X / closedBallMembership + (X + 3 * x - 2 - ι (IsogenyEstimates.p l C)) * submoduleRatFunc +
      2 * x * (x - 1) * derivationRatFunc_2 submoduleRatFunc - 1)) =
      ι (δ (IsogenyEstimates.p l C) - IsogenyEstimates.a l * (IsogenyEstimates.p l C ^ 2 + 2 * l * IsogenyEstimates.p l C + l - IsogenyEstimates.Q l C)) + ι 0 * x := by
    rw [hInlIdentity_3]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (IsogenyEstimates.V.submoduleMonic submoduleInProof l hAlgebraMapNeZero hl1Impl _ _ _ hRatFunc_2).2.1
  have integerInProof_21 : δ (IsogenyEstimates.p l C) = IsogenyEstimates.a l * (IsogenyEstimates.p l C ^ 2 + 2 * l * IsogenyEstimates.p l C + l - IsogenyEstimates.Q l C) := by
    linear_combination hp
  have hAddStrictBound_2 : δ (IsogenyEstimates.a l) = -(2 * IsogenyEstimates.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ hMulIdentity_300
    have hδ2 : δ (2 : submoduleInProof) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (IsogenyEstimates.a l) * h - δ (IsogenyEstimates.a l) * hMulIdentity_300
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (IsogenyEstimates.elimGt l C) (IsogenyEstimates.D ℤ (IsogenyEstimates.charpolyCarrier ℤ))
    rw [IsogenyEstimates.oneIdentity_50, map_one, hδ]
  · show δ (IsogenyEstimates.a l) = MvPolynomial.aeval (IsogenyEstimates.elimGt l C) (IsogenyEstimates.D ℤ (IsogenyEstimates.YaImpl ℤ))
    rw [IsogenyEstimates.powIdentity_186]
    simp [IsogenyEstimates.YaImpl, IsogenyEstimates.charpolyCarrier, IsogenyEstimates.elimGt, hAddStrictBound_2]
  · show δ (IsogenyEstimates.P l C) = MvPolynomial.aeval (IsogenyEstimates.elimGt l C) (IsogenyEstimates.D ℤ (IsogenyEstimates.charpolyCarrier_2 ℤ))
    rw [IsogenyEstimates.algebraMapIdentity_105]
    simp [IsogenyEstimates.YaImpl, IsogenyEstimates.charpolyCarrier, IsogenyEstimates.charpolyCarrier_2, IsogenyEstimates.charpolyCarrier_4, IsogenyEstimates.ratFunc_6, IsogenyEstimates.elimGt, IsogenyEstimates.P, integerInProof_21, hδ]
    linear_combination -hMulIdentity_300
  · show δ (IsogenyEstimates.Q l C) = MvPolynomial.aeval (IsogenyEstimates.elimGt l C) (IsogenyEstimates.D ℤ (IsogenyEstimates.charpolyCarrier_4 ℤ))
    rw [IsogenyEstimates.mulIdentity_434]
    simp [IsogenyEstimates.YaImpl, IsogenyEstimates.charpolyCarrier_2, IsogenyEstimates.charpolyCarrier_4, IsogenyEstimates.charpolyCarrier_3, IsogenyEstimates.elimGt, IsogenyEstimates.P, hLogIdentity_18, hk1Impl, hk2Impl]
    ring
  · show δ (IsogenyEstimates.R l C) = MvPolynomial.aeval (IsogenyEstimates.elimGt l C) (IsogenyEstimates.D ℤ (IsogenyEstimates.charpolyCarrier_3 ℤ))
    rw [IsogenyEstimates.powIdentity_198]
    simp [IsogenyEstimates.YaImpl, IsogenyEstimates.charpolyCarrier_2, IsogenyEstimates.charpolyCarrier_4, IsogenyEstimates.charpolyCarrier_3, IsogenyEstimates.elimGt, IsogenyEstimates.P, hValueEqZero_15, hk1Impl, hk2Impl]
    ring

end

end IsogenyEstimates.V.RatFuncAlgebraMapNeZeroTheory
