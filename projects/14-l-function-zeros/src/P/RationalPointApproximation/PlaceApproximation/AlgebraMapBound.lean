module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ArtinLSeries.LamDenseIsDenseLamData.MLeNRLeTheory

theorem algebraMapBound_15 : ∃ C : ℝ, 0 < C ∧ ∀ R Θ algebraMapInProof : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ algebraMapInProof →
    ∃ ν : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν ∧
      8 + ν * algebraMapInProof * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
        C * algebraMapInProof * R * Real.log (2 * R * (1 + Θ)) ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro R Θ algebraMapInProof hR hΘ hc
  have hR0Impl : (0 : ℝ) ≤ R := by linarith
  have hRBound_2 : 0 ≤ R * Θ := mul_nonneg hR0Impl hΘ
  set Y := 3 * R * (1 + Θ) with hY
  set X := 2 * R * (1 + Θ) with hX
  have hLamIdentity_3 : 3 ≤ Y := by rw [hY]; nlinarith
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have hPowEqPowPos : 0 < Y := by linarith
  have hXPos : 0 < X := by linarith
  have hYX : Y ≤ 2 * X := by rw [hY, hX]; nlinarith
  have hex : ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  obtain ⟨ν, hν, hLogLeLogIff⟩ : ∃ ν : ℕ, Y ^ 2 ≤ 2 ^ ν ∧ ∀ m < ν, ¬ Y ^ 2 ≤ 2 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have realInProof_32 : ν ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hν
    nlinarith
  have hupImpl : (2 : ℝ) ^ ν ≤ 2 * Y ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    have hk := hLogLeLogIff k (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith
  refine ⟨ν, hν, ?_⟩
  have ha : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have halImpl : Real.log 2 ≤ Real.log X := (Real.log_le_log_iff (by norm_num) hXPos).2 hX2
  have hAlgebraMapNeZero : 0 ≤ Real.log X := by linarith
  have hLogBound_41 : Real.log Y ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) hXPos.ne']
    exact (Real.log_le_log_iff hPowEqPowPos (by linarith)).2 hYX
  have hLogEqBy_60 : (ν : ℝ) * Real.log 2 ≤ 3 * Real.log 2 + 2 * Real.log X := by
    have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).2 hupImpl
    rw [Real.log_mul (by norm_num) (pow_pos hPowEqPowPos 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK : Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤ 8 * Real.log X := by
    have he : (2 : ℝ) ^ (ν + 1) * (3 * R) * (1 + Θ) = 2 * 2 ^ ν * Y := by rw [hY]; ring
    rw [he, Real.log_mul (by positivity) hPowEqPowPos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have hLogEqBy_103 : (ν : ℝ) * Real.log X ≤ 7.25 * Real.log X ^ 2 := by
    have h1 : (ν : ℝ) * Real.log 2 * Real.log X ≤ (3 * Real.log 2 + 2 * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right hLogEqBy_60 hAlgebraMapNeZero
    have h2 : (ν : ℝ) * Real.log X * 0.6931471803 ≤ (ν : ℝ) * Real.log X * Real.log 2 :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    have h3 : Real.log 2 * Real.log X ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right halImpl hAlgebraMapNeZero
    nlinarith
  have hP : (100 : ℝ) ≤ algebraMapInProof * R := by nlinarith
  have hl2Impl : (0.48 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  have hPl : (100 : ℝ) * 0.48 ≤ algebraMapInProof * R * Real.log X ^ 2 :=
    mul_le_mul hP hl2Impl (by norm_num) (by linarith)
  have hA : (ν : ℝ) * algebraMapInProof * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
      (ν : ℝ) * algebraMapInProof * (3 * R) * (8 * Real.log X) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hB : algebraMapInProof * R * ((ν : ℝ) * Real.log X) ≤ algebraMapInProof * R * (7.25 * Real.log X ^ 2) :=
    mul_le_mul_of_nonneg_left hLogEqBy_103 (by linarith)
  nlinarith

end ArtinLSeries.LamDenseIsDenseLamData.MLeNRLeTheory
