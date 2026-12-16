module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.CoefficientNets

open Classical

theorem logIdentity_71 (g : TendstoFinsetSumCondition) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (hSubMemPow : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (matrixInProof_139 r η ⌊Real.log ε₁ / η⌋ l).of_applyInProof h η =
      icoIndicator_3 g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : matrixInProof_2 κ r) := by
  have hValueNonneg_21 : 0 < η := hη ▸ g.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 50 := hη ▸ g.hLe_3
  have hh : 0 < h := hβ ▸ mul_pos g.hValuePos (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) hValueNonneg_21.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have differentiableOnEqExp : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [differentiableOnEqExp, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) hValueNonneg_21.le)).symm
  generalize existsDenCast : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize hLogIdentity_7 : ⌈Real.log 2 / η⌉₊ = hMap at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : icoIndicator_3 g kl kl hMap ((k, l) : matrixInProof_2 κ r) =
      icoIndicator_3 (Base.expMulPos h η hh hValueNonneg_21 hOneBound_22 kl hMap) kl kl hMap ((k, l) : matrixInProof_2 κ r) := by
    unfold icoIndicator_3 TendstoFinsetSumCondition.tendstoGtElimDistinct
    rw [hβ', hη]
    rfl
  rw [hnt, Base.icoIndicatorEqMatrix hh hValueNonneg_21 hOneBound_22 kl hMap]
  congr 1
  funext j k'
  simp only [matrixInProof_139, Base.matrixInProof_223, hfl, hce, Nat.sub_sub]

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
