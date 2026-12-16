module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.RampProfileBounds.ExpLeLog

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.HPosCoeInvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArtinLSeries.CutOutInWeightImpl

theorem subalgebraLeCard : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * artinLSeriesCutOutInWeight_3 h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ expLog_3 h η k₀, μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)) ∧ artinLSeriesCutOutInWeight β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n)) ≤
          ResidueFamilyEstimates.oneInProof sc 1 := by
  obtain ⟨c, hc⟩ := ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory.expLeLog
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc hN hR P hP
  obtain ⟨hr, ha, h2, hIooIdentity, hend, -, hErrBound⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have hPosOfMulPosRightIdentity : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hWideBound : 0 < artinLSeriesCutOutInWeight_2 β r := by
    have := hN.hOneLeR
    unfold artinLSeriesCutOutInWeight_2
    omega
  have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by exact_mod_cast hWideBound
  have haW : 0 < artinLSeriesCutOutInWeight_3 h := by
    unfold artinLSeriesCutOutInWeight_3
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 hPosOfMulPosRightIdentity]
  · intro μ hμ
    exact hIooIdentity μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left hend hh.le])
  · have ht : ((rangeIdentity_4 h β r : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
      unfold rangeIdentity_4
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(IndicatorProfiles.leTransPushNeg (P : ℕ) (artinLSeriesCutOutInWeight β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.HPosCoeInvTheory
