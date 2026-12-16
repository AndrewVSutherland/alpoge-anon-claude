module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.PrimesZModIdentity
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.Primes
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ZModGtDepth

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem SubmoduleExpIdentityCondition.split {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : SubmoduleExpIdentityCondition w ω S n a q B e) :
    SubmoduleExpIdentityCondition w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.subalgebraInProof ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, setoidInProof_19, submoduleSize_26, hIZ, hXI, hIX⟩ := ArithmeticCondition.existsSubmoduleExpIdentity_2 (D := w.D) q q'
  have hZu : IsUniformLocal Z := (indepIff.1 setoidInProof_19).1
  have hXLeExp : IsUniformLocal X' := (indepIff.1 setoidInProof_19).2.1
  have hst' := CurryArrowCongrTheory.elimGt_15 ha hσ θ
  refine IsGaloisNatCastZmodValTheory.hXConj_2 hst' hω (X := fun γ o => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o) (ArithmeticCondition.submoduleIndepEquivGt_3 setoidInProof_19) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, hInfinitePlaceEqLog, rationalInProof_6⟩ :=
    h (fun α o => expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α))) (ArithmeticCondition.expIdentityGt_2 (w.linearIndependentMemSubmodule 1) setoidInProof_19)
  have hHZ := ArithmeticCondition.expIdentityLePow_2 hZu hS0.le (fun α => (hq α).1) hcard
  have hHLeAdd := ArithmeticCondition.expIdentityLePow_2 hXLeExp hS0.le (fun α => (hq' α).1) hcard
  have hHIPos : H (submoduleSize I) ≤ S ^ 2 := (logIdentityCardBoundLe hZu.1 hIZ).trans hHZ.1
  have hSubmoduleSizeIdentity_2 : H (submoduleSize I') ≤ S ^ 2 := (logIdentityCardBoundLe hXLeExp.1 hIX).trans hHLeAdd.1
  obtain ⟨y, hy, hDepGtIdentity⟩ := w.isRatGtDist hreg hy₀ hB hZu.1 hXLeExp.1 hHZ.1 hHLeAdd.1 hHIPos hSubmoduleSizeIdentity_2 hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    CurryArrowCongrTheory.zModGtDepth hreg ha hσ hq hq' hqqImpl hbig hθ hTS hd setoidInProof_19 submoduleSize_26 hIZ hXI hIX rationalInProof_6 y hP
  choose! E hE hclImpl using key
  refine w.oneDivLeOneDivOfLeSqrtLog hreg
    (CurryArrowCongrTheory.lamGt_20 hreg ha hσ θ hq hq' hqqImpl hbig setoidInProof_19) hy le_rfl E hE hf₀
    (by linarith) hInfinitePlaceEqLog ?_
  exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hDepGtIdentity le_rfl fun P hP hg => hclImpl P hP hg


end ArtinLSeries.GaloisConjugateShifts
