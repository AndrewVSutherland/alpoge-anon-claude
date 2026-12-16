module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.MaxMin
public import P.GaloisPrimeEstimates.BumpProfiles.ExistsNeZeroLog
public import P.GaloisPrimeEstimates.TowerConstants.HstToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

set_option maxHeartbeats 800000 in
theorem iccEqPrimes (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 2 ≤ Ls → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    Ls ^ c ≤ S → 100 * Ls ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ Ls → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) β (fun _ => q₁) (l * Ls ^ c₀) (200 / S) →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_5 η (μ / l)).toNNReal) β
      (fun _ => q) (l * Ls ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := PairMemDomUpperData.existsNeZeroLog L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G Ls l η q q₁ _ _ U hreg hAlgebraMapLeT hL hSLImpl hPL hLc hBallMembership toBlocksInProof_2 hPowLeG_3 hPInProof_5 hPInProof_4 hη hLe_61 hLBound_2 hl hP elimSym_2 hNormEqBy_5
    hq₁ measurableSetInProof_34 extInProof hIccMembership h
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hL1Impl : (1 : ℝ) ≤ Ls := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have hPowEqSqrtNonneg : 10000 * Ls ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have hLipschitzOnWithIdentity : Ls ≤ S := by nlinarith
  have hPowEqLeTrans_41 : Ls ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ hL1Impl (by omega)) hLc
  have hPowEqOneLePow_23 : (1 : ℝ) ≤ Ls ^ c₁ := one_le_pow₀ hL1Impl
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
  obtain ⟨f, hfm, hfb, hf, hOneNeZeroIdentity⟩ := hc₁ w ω β S G Ls l η q₁ U hreg hAlgebraMapLeT hL hSLImpl hPL hPowEqLeTrans_41 hBallMembership toBlocksInProof_2 hPowLeG_3 hPInProof_5 hPInProof_4
    hη hLe_61 hLBound_2 hl hP hPowEqBy_11 measurableSetInProof_34 extInProof hIccMembership h
  have hSBound_7 : 1 / η ≤ S := hLBound_2.trans hLipschitzOnWithIdentity
  have differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLipschitzOnWithIdentity
  have unitInProof_3 : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hPInProof_4, fun P hP' => ?_⟩
    have := hPowEqBy_11 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have memComplSingletonIff : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 hAlgebraMapNeZero
  have hLogBound_44 : l * Ls ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left hPowEqLeTrans_41 hAlgebraMapNeZero
  have hB : l * Ls ^ c₁ ≤ G := by nlinarith
  have hB' : l * Ls ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have hlength : Ls ≤ Ls ^ 2 := by nlinarith
  have hMulEqHlength : 702 * Ls ≤ S := by linarith [hPowEqSqrtNonneg, hlength, sq_nonneg Ls]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hLamIdentity_7 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have heImpl : 700 / S + 2 / S ≤ 1 := by rw [hLamIdentity_7, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [hLamIdentity_7]
    have h1 : 1 / η * (702 / S) ≤ Ls * (702 / S) := by
      apply mul_le_mul_of_nonneg_right hLBound_2; positivity
    have h2 : Ls * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := PairMemDomUpperData.primesGtToNNReal_3 (l := l) hreg hη hLe_61 hSBound_7 differentiableOnEqExp elimSym_2 unitInProof_3 hqqImpl hfm hfb hf hB hB' he heImpl
    hce hOneNeZeroIdentity
  have hptImpl : (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_5 η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_2 η (μ / l)).toNNReal := rfl
  rw [hptImpl]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ Ls ^ 2 := by nlinarith
    have hClosedBallMembership : (0 : ℝ) ≤ l * Ls ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * Ls ^ c₁ := le_trans hPowLeA (le_mul_of_one_le_right hAlgebraMapNeZero hPowEqOneLePow_23)
    have h2 : l * Ls ^ c₁ * 2 ≤ l * Ls ^ c₁ * Ls ^ 2 := mul_le_mul_of_nonneg_left hL2 hClosedBallMembership
    have h3 : l * Ls ^ c₁ + 2 * S ^ 30 ≤ l * Ls ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * Ls ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * Ls ^ (c₁ + 2)) := by gcongr
      _ = l * Ls ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have h9Impl : (702 : ℝ) + η ≤ 900 := by linarith only [hLe_61]
    have hMulEqMulNonneg_36 : (0 : ℝ) ≤ η * S := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right h9Impl hMulEqMulNonneg_36

end ZeroFreeHalfPlane.Field.QuantitativeImpl
