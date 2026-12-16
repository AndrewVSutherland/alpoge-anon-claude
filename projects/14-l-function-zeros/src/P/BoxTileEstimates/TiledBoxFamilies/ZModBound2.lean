module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ResidueCoordinates.EvalEqZero
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.ValAddOfLtCoeIcoTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem zModBound_27 {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : MixedSampleSpace → ZMod Q₂} (hB : IsUniformLocal B₂) {V : MixedSampleSpace → ℕ}
    (hV : ∀ o, V o < Q) :
    eventProbability (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have hZMod_12 : V o < Q₂ := by have := hV o; omega
    have hvImpl : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt hZMod_12
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [hvImpl]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, hvImpl]
    push_cast
    ring
  refine le_trans (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe himp) ?_
  have hc := ZeroFreeHalfPlane.DivModUniqueSetOfOrTheory.cardBound_63 hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end ArtinLSeries.MatrixDimDimData.ValAddOfLtCoeIcoTheory_2
