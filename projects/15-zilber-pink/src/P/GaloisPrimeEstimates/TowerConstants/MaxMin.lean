module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.ResidueConePoints.DigitShiftInvariance.ZModEqIndicatorIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.MaxMin
public import P.GaloisPrimeEstimates.TowerConstants.HstToNNReal2
public import P.GaloisPrimeEstimates.BumpProfiles.ExistsNeZeroLog2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def maxMin_5 (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem iccEqPrimes (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_5 η (μ / l)).toNNReal)
      (fun _ => q) (l * L ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := PairMemDomUpperData.existsNeZeroLog c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω S G L l η q q₁ _ _ U hreg hL hSLImpl hPL hLc hBallMembership toBlocksInProof_2 hPowLeG_3 hPInProof_5 hPInProof_4 hη hLe_61 hLBound_2 hl hP elimSym_2 hNormEqBy_5 hq₁
    measurableSetInProof_34 extInProof hIccMembership h
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hL1Impl : (1 : ℝ) ≤ L := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have hPowEqSqrtNonneg : 10000 * L ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have hLipschitzOnWithIdentity : L ≤ S := by nlinarith
  have hPowEqLeTrans_41 : L ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ hL1Impl (by omega)) hLc
  have hPowEqOneLePow_23 : (1 : ℝ) ≤ L ^ c₁ := one_le_pow₀ hL1Impl
  have hLeTransIdentity_118 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) toBlocksInProof_2
  have hPowLeA : 2 * S ^ 30 ≤ l := by
    have hPowBound_74 : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := toBlocksInProof_2
  have hPowIdentity_67 : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have hqqImpl : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [hPowIdentity_67]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hPowEqBy_11 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := hNormEqBy_5 P hP'
    have memComplSingletonIff : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 memComplSingletonIff
      _ ≤ q₁ := hqqImpl
  obtain ⟨f, hfm, hfb, hf, hOneNeZeroIdentity⟩ := hc₁ w ω S G L l η q₁ U hreg hL hSLImpl hPL hPowEqLeTrans_41 hBallMembership toBlocksInProof_2 hPowLeG_3 hPInProof_5 hPInProof_4 hη hLe_61
    hLBound_2 hl hP hPowEqBy_11 measurableSetInProof_34 extInProof hIccMembership h
  have hSBound_7 : 1 / η ≤ S := hLBound_2.trans hLipschitzOnWithIdentity
  have differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLipschitzOnWithIdentity
  have unitInProof_3 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hPInProof_4, fun P hP' => ?_⟩
    have := hPowEqBy_11 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have memComplSingletonIff : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hl2Impl : l ^ 2 ≤ G := hPowLeG_3
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := by linarith
  have hLogBound_44 : l * L ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left hPowEqLeTrans_41 hAlgebraMapNeZero
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 hAlgebraMapNeZero
  have hB : l * L ^ c₁ ≤ G := by nlinarith
  have hB' : l * L ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have hlength : L ≤ L ^ 2 := by nlinarith
  have hMulEqHlength : 702 * L ≤ S := by linarith [hPowEqSqrtNonneg, hlength, sq_nonneg L]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hLamIdentity_7 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have heImpl : 700 / S + 2 / S ≤ 1 := by rw [hLamIdentity_7, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [hLamIdentity_7]
    have h1 : 1 / η * (702 / S) ≤ L * (702 / S) := by
      apply mul_le_mul_of_nonneg_right hLBound_2; positivity
    have h2 : L * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := PairMemDomUpperData.primesGtToNNReal_3 (l := l) hreg hη hLe_61 hSBound_7 differentiableOnEqExp elimSym_2 unitInProof_3 hqqImpl hfm hfb hf hB hB' he heImpl hce
    hOneNeZeroIdentity
  have hptImpl : (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_5 η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_2 η (μ / l)).toNNReal := rfl
  rw [hptImpl]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
    have hClosedBallMembership : (0 : ℝ) ≤ l * L ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * L ^ c₁ := le_trans hPowLeA (le_mul_of_one_le_right hAlgebraMapNeZero hPowEqOneLePow_23)
    have h2 : l * L ^ c₁ * 2 ≤ l * L ^ c₁ * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hClosedBallMembership
    have h3 : l * L ^ c₁ + 2 * S ^ 30 ≤ l * L ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * L ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * L ^ (c₁ + 2)) := by gcongr
      _ = l * L ^ (c₁ + 2) / η := by ring
  · have hValueNonneg_21 : 0 < η := hη
    have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ZeroFreeHalfPlane
