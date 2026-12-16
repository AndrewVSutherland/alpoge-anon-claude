module
public import P.LogMeasureWeights.LatticeResidueCounting.ZModLeSubmodule
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.LogMeasureWeights.LatticeResidueCounting.IffCoordGt

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem locIdentity_29 {ω : TotalDegreeRegularCondition} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (hSYImpl : S ^ 5 ≤ (Y : ℝ)) (consValFinOne : ω.ValFrameCondition Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    SubmoduleZModCondition_3 ω S n (submoduleInProof_156 Y N') (Y * N') Y := by
  have hY0Impl : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hOneIdentity_12 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := zModIdentity_56 hY hN (N' := N')
    exact ⟨X, hX, by simp [submoduleInProof_156, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := locIdentity_14 hY hN (N' := N')
    exact ⟨g, by simpa [submoduleInProof_156] using hg₁, by simpa [submoduleInProof_156] using hg₂⟩
  · intro P hP
    obtain ⟨hYBound, hPY⟩ := consValFinOne P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have hPosOfMulPosRightIdentity : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have hSumMemRange : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have hExpEqLogLeIffLeExp : (1 : ℝ) ≤ 2 * Y := by linarith
      have hNatDegreeBound : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := hNatDegreeBound ▸ hq
      have hNpos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have hkeyImpl : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ hExpEqLogLeIffLeExp (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans hkeyImpl
          nlinarith
        exact_mod_cast hSumMemRange.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := zModLeSubmodule_4 (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ hPosOfMulPosRightIdentity) hmN (N' := N')
      have hErrBound : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ rankLeMinpoly S := by
        have hPowEqLeTrans_19 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hSYImpl 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have hMDivisibility : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [hMDivisibility] at hkeyImpl
          nlinarith [pow_pos hY0Impl 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [rankLeMinpoly, div_le_iff₀ hNpos]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left hPowEqLeTrans_19 (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨iffCoordGt.2 hU, ?_⟩, by simpa [submoduleInProof_156] using hI⟩
      intro α
      fin_cases α
      · simpa [submoduleInProof_156] using he₁.trans (by exact_mod_cast hErrBound)
      · simpa [submoduleInProof_156] using he₂.trans (by exact_mod_cast hErrBound)

end ZeroFreeHalfPlane
