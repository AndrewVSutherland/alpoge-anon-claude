import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory

noncomputable section

def kkImpl (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem valueNonneg_446 (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ kkImpl A B m := by
  unfold kkImpl
  positivity

theorem mulLePow_110 (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (IsogenyEstimates.CutOutInWeightContainsSpecial A B (m * d) : ℝ) ≤ kkImpl A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hAdjoinMembership : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold IsogenyEstimates.CutOutInWeightContainsSpecial kkImpl
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def zilberPinkHeightsIdentity (B : ℕ) : ℕ := (B + 4) * (IsogenyEstimates.k1Impl + 2) * 360

def coeffEqConstantCoeff (A : ℝ) (B : ℕ) : ℝ := 6 * IsogenyEstimates.isElliptic ^ 2 * (360 * kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2)) ^ 360

def coeffIdentity_3 (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * kkImpl A B 72 ^ IsogenyEstimates.k1Impl + C) ^ 4

theorem powBoundInProof_1184 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * kkImpl A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := mulLePow_110 A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have hkkImpl := valueNonneg_446 A hA B 6
  have s1 : (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (k + 2) ≤
      kkImpl A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (k + 2) ≤ (kkImpl A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * kkImpl A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (kkImpl A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have h6Impl : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * kkImpl A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 h6Impl
    _ = _ := (mul_assoc _ _ _).symm

theorem powBoundInProof_602 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    injectiveNeSubmatrix A B d ≤ coeffEqConstantCoeff A B * (d : ℝ) ^ zilberPinkHeightsIdentity B := by
  unfold injectiveNeSubmatrix coeffEqConstantCoeff zilberPinkHeightsIdentity
  have e : (2 * IsogenyEstimates.isElliptic_2) = ((360 : ℕ) : ℝ) := by norm_num [IsogenyEstimates.isElliptic_2]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact powBoundInProof_1184 A hA B d hd IsogenyEstimates.k1Impl IsogenyEstimates.isElliptic

theorem powBoundInProof_1362 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * kkImpl A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := mulLePow_110 A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have hkkImpl := valueNonneg_446 A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have polynomialInProof_117 : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k ≤
      kkImpl A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k ≤ (kkImpl A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ kkImpl A B 72 ^ k := pow_nonneg hkkImpl _
  have hd0Impl : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k + C ≤
      (576 * kkImpl A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (kkImpl A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC polynomialInProof_117
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * kkImpl A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * kkImpl A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem coeffIdentityBound (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    logLeSubmodule A B d C ≤ coeffIdentity_3 A B C * (d : ℝ) ^ zilberPinkHeightsIdentity B := by
  unfold logLeSubmodule coeffIdentity_3 zilberPinkHeightsIdentity
  exact powBoundInProof_1362 A hA B d hd C hC IsogenyEstimates.k1Impl

theorem valueNonneg_411 (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ coeffEqConstantCoeff A B := by
  unfold coeffEqConstantCoeff
  have := valueNonneg_446 A hA B 6
  have : 0 ≤ 360 * kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2) := by positivity
  positivity

theorem coeffIdentityNonneg (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ coeffIdentity_3 A B C := by
  unfold coeffIdentity_3
  positivity

theorem subgroupCondition_13 : JInvariantUnlikelyIntersections.G.SubgroupCondition_7 := by
  intro hG3 subgroupInProof_13
  obtain ⟨C, hC0Impl, hC⟩ := subgroupInProof_13
  intro B
  have hk0Impl : 0 < zilberPinkHeightsIdentity B := by
    unfold zilberPinkHeightsIdentity
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(zilberPinkHeightsIdentity B : ℝ), by exact_mod_cast hk0Impl, fun A hA hU => ?_⟩
  have hA0Impl : 0 ≤ A := by linarith
  have h1 := valueNonneg_411 A hA0Impl B
  have h2 := coeffIdentityNonneg A B C
  refine ⟨1 + coeffEqConstantCoeff A B + coeffIdentity_3 A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hValueEqZero_19 : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ zilberPinkHeightsIdentity B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy hcmImpl hr => ?_, fun x hx hcmImpl => ?_⟩
  · have := hG3 A B hA hU F hF x y N hx hy hcmImpl hr
    have := powBoundInProof_602 A hA0Impl B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx hcmImpl
    refine ⟨N, hN2, ?_, hr⟩
    have := coeffIdentityBound A hA0Impl B _ hd C hC0Impl
    nlinarith

end

end JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory

namespace JInvariantUnlikelyIntersections.G

theorem subgroupCondition_4 : JInvariantUnlikelyIntersections.G.SubgroupCondition_7 := JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.subgroupCondition_13

end JInvariantUnlikelyIntersections.G
