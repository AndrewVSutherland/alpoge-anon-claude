module

public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.AddGtZModGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

theorem mulLeDist_3 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ) [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (naturalInProof_52 i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (mvPolynomialGt_2 i)) → (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) →
      (∀ i τ j μ, a i τ j μ ≤ s τ j μ) → (∀ i, naturalInProof_52 i * E.Υ ≤ mvPolynomialGt_2 i) →
      IsUniformLocal (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      dist (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 (fun i => computableGtSub (X i) (D i)) ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D))
        (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 X ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE ι _ _ m a s mvPolynomialGt_2 naturalInProof_52 _ _ X D hι haf hsfImpl hle hq hXD => ?_⟩
  obtain ⟨hc, hZT, -⟩ := hE
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hLeTransIdentity_87 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hZT
  have hCardEqBy_80 : 2 * (Fintype.card ι : ℝ) ≤ E.sc.T := by
    have h1 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ hZ1 (by omega)) hZT
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      nlinarith [pow_pos hZ0 κ, E.hZBound]
    linarith
  have hc1 : 1 ≤ E.matrixInProof_11 := by omega
  have powDvdIdeal : ∀ {b : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData m b q → lamInProof E.w E.sc E.matrixInProof_11 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have hIsProbabilityMeasureEqUnfold : ∀ i, eventProbability (fun o => E.w.submoduleInProof_5 1 (computableGtSub (X i) (D i)) o ≠
      E.w.submoduleInProof_5 1 (X i) o + (fun _ => (-1 : 𝓞 L)) i * E.w.submoduleInProof_5 1 (D i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hw := (ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.infinitePlaceLeCard (X i) (D i) (indepIffMono hXD i)
      (fun y => -lieLeNorm (E.w.linearIndependentMemSubmodule 1) y) (MvPolynomialCardCondition_2 := naturalInProof_52 i) (fun δ => qBound_8 E δ)).2
    rw [zModReprGt]
    refine le_trans (le_of_eq (ExportDependsOnTheory.propextSubmoduleEq fun o => ?_)) (le_trans hw ?_)
    · beta_reduce
      rw [neg_one_mul]
    · have hqX : (0 : ℝ) < mvPolynomialGt_2 i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (mvPolynomialGt_2 i))
      have hLtOfLtOfLeIdentity_6 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
      have hDegreeOfNeZero : ((naturalInProof_52 i : ℕ) : ℝ) * (E.Υ : ℝ) ≤ mvPolynomialGt_2 i := by exact_mod_cast hq i
      have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
      have hdivImpl : (Fintype.card E.w.D :  ℝ) * ((naturalInProof_52 i : ℕ) : ℝ) / mvPolynomialGt_2 i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) := by
        rw [div_le_div_iff₀ hqX hLtOfLtOfLeIdentity_6]
        nlinarith [mul_le_mul_of_nonneg_left hDegreeOfNeZero hd0Impl]
      exact le_trans hdivImpl (cardBound_190       E hc1 hLeTransIdentity_87)
  have hsh := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_24 E.ℛ (q := mvPolynomialGt_2) (q' := naturalInProof_52) (q'' := mvPolynomialGt_2) (a := a) (a' := fun _ => s)
    hCardEqBy_80 hc1 (fun i => powDvdIdeal (haf i)) (fun i => powDvdIdeal (hsfImpl i)) hle (fun i => (haf i).2.2.2.2) (fun i => (hsfImpl i).2.2.2.2)
    (fun i => (haf i).2.2.2.2) (X := X) (Y := D) (X' := fun i => computableGtSub (X i) (D i)) hXD (addGtZModGt hXD)
    (fun _ => -1) (fun _ => Or.inr rfl) hIsProbabilityMeasureEqUnfold
  have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := by linarith
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos hZ0 k) (pow_le_pow_left₀ hZ0.le hLeTransIdentity_87 k)
  calc _ ≤ _ := E.S.res.distBound_9 _ _
    _ ≤ _ := hsh
    _ ≤ _ := hEBound

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
