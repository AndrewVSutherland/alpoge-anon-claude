module
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxFamilies.ProductApproximation.PowLeOne

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory

open ArtinLSeries.CutOutInWeightImpl

theorem cardIdentity_123 (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (SubringOrderExponentTestData Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (artinLSeriesCutOutInWeight (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [mulIdentity_472]

theorem cardBound_223 (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := cardCardPosIff (r := n) hh
  haveI : Nonempty (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) n h₀) :=
    Fintype.card_prod Φ (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) n h₀)
  have eL : (Fintype.card (ArtinLSeriesCutOutInWeightCarrier Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have mulBoundInProof_3 : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := cardBound_116 Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (ArtinLSeriesCutOutInWeightCarrier_2 (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((artinLSeriesCutOutInWeight (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [mulIdentity_472] at h2
    rw [eL, mulBoundInProof_3]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [hn0Impl] : (0 : ℝ) ≤ n + 1)]
  · have h1 := powLeCard_11 (r := n) hh
    push_cast at h1; rw [mulIdentity_472] at h1
    rw [eL, mulBoundInProof_3]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [hn0Impl] : (0 : ℝ) ≤ n + 1))]

end ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory
