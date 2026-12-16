module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MatrixBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisMLeNTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_101 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ conePairing (F.matrixInProof_23 j) (F.CastCharZeroIntegerData w) := by
  intro κ k
  obtain ⟨c₁, hSubalgebraIdentity_5⟩ := residueIdentityLeTop (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have hE1 : E.SubringLamCondition c₁ := SubringLamCondition.mono (le_max_left _ _) hE
  have hE2Impl : E.SubringLamCondition (k + 2 * κ + 2) := SubringLamCondition.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE2Impl.1
  have elimSym_2 : E.MatrixPosCardBitsData F.m F.c F.q := (hSubalgebraIdentity_5 E hE1 F).1 F.c (by simp) F.q (by simp)
  have addBoundCls : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.c :=
    ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hU := (elimCoeffIdentity F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.valuePos; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ conePairing (w i • F.matrixInProof_23 i) (F.matrixInProof_23 j) := by
    intro i
    have h0 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ hc1 addBoundCls addBoundCls elimSym_2.2.2.2.2 elimSym_2.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [matrixIdentity_4]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * conePairing (F.matrixInProof_23 i) (F.matrixInProof_23 j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ conePairing (F.matrixInProof_23 j) (F.CastCharZeroIntegerData w) := by
    have h := SurjectiveEvalDistCommTheory.matrixBound_122 Finset.univ (fun i => w i • F.matrixInProof_23 i) (F.matrixInProof_23 j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, conePairing (w i • F.matrixInProof_23 i) (F.matrixInProof_23 j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [matrixIdentity]
    show _ ≤ conePairing (boxSum Finset.univ fun i => w i • F.matrixInProof_23 i) _
    linarith
  have finsuppSingle_53 := SurjectiveEvalDistCommTheory.powLeOne_10 E k κ hE2Impl
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hPowEqPowAdd : 0 < E.Z ^ k := by positivity
  have hPowEqLeTrans_11 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hkeyImpl : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left hPowEqLeTrans_11 (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right finsuppSingle_53 hPowEqPowAdd.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisMLeNTheory

end
