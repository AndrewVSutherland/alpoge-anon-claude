module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBoundLeDist
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentityLeDist
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artinLSeriesLocalResolutionData_15 {E : LocalResolutionData L} {m r : ℕ} {δ δ' : ℝ} {a : MeasurableBddAboveCarrier L} (hδ : δ ≤ δ')
    (h : E.TopSubmoduleCondition m r δ a) : E.TopSubmoduleCondition m r δ' a :=
  fun hs X H hMvPolynomialNeMulNeZero_2 => (h hs X H hMvPolynomialNeMulNeZero_2).trans hδ

private theorem topInProof_18 {E : LocalResolutionData L} {m r q : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r q) : E.NumberFieldCloseLogHeightSetupData m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q hOneBound_29) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem powBoundInProof_1216 {Z : ℝ} (hZImpl : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hZImpl) _) (pow_le_pow_right₀ hZImpl h)

theorem localResolutionDataSubring_2 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.TopSubmoduleCondition m r (E.Z ^ k')⁻¹ a → E.NeZeroSubmoduleCondition m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := PowLePowDvdPowTheory.finrankBoundLeDist (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := PowLePowDvdPowTheory.expIdentityLeDist (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm realInProof_34 hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hτ : 0 < E.sc.τ := E.sc.valuePos_2
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.TopSubmoduleCondition m r (E.Z ^ k₂)⁻¹ a :=
    artinLSeriesLocalResolutionData_15 (powBoundInProof_1216 hZ1 (le_max_left _ _)) hT
  have hT₃ : E.TopSubmoduleCondition m r ε a := artinLSeriesLocalResolutionData_15 (powBoundInProof_1216 hZ1 (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : MixedSampleSpace → expIdentity E.w.D q₀), E.NumberFieldCloseLogHeightSetupData m r q₀ → IsUniformLocal X₀ →
      ∃ Y : MixedSampleSpace → expIdentity E.w.D E.top, IsUniformLocal Y ∧ eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.rangeInclusion a q₀ X₀) (E.rangeInclusion a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ hValuationIdentity_3
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm realInProof_34 hmn ha hr hT₂ q₀ X₀ hq₀ hqt hValuationIdentity_3
    · subst hqt
      refine ⟨X₀, hValuationIdentity_3, ?_, ?_⟩
      · rw [ENNRealIsDenseTheory.valueEqZero_28 (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, hElimEqBy, differentiableOnBall_3⟩ := lift q X hq hX
  obtain ⟨Y', hY', hHYLift, hDifferentiableOnEqDeriv⟩ := lift q' X' hq' hX'
  have hres' : eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      ENNRealIsDenseTheory.addBound_5 hElimEqBy hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have hAddNeNegZero : eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      ENNRealIsDenseTheory.addBound_5 h12 hHYLift (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm realInProof_34 hmn ha hr (topInProof_18 hq) ε hT₃ Y Y' hY hY' hres'
  have hPowEqPowAdd : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have hPowEqLeTrans_7 : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.hZBound (le_self_pow₀ hZ1 (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos hZ1) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.rangeInclusion a q X) (E.rangeInclusion a q' X')
      ≤ dist (E.rangeInclusion a q X) (E.rangeInclusion a E.top Y) + dist (E.rangeInclusion a E.top Y) (E.rangeInclusion a E.top Y') +
          dist (E.rangeInclusion a E.top Y') (E.rangeInclusion a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.rangeInclusion a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hPowEqPowAdd

end ArtinLSeries.LocalResolutionData

end
