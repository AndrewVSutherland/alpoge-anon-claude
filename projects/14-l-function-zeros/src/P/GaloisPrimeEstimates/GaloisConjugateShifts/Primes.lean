module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.HXConj
public import P.GaloisPrimeEstimates.ProfileRealization.Split
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.CurryArrowCongrTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def primesInProof_14 {σ : Type} (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    Nat.Primes → (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ) (fun α j μ => a P (α, i.2) j μ - θ) i.1

omit [IsGalois ℚ L] in
theorem elimGt_15 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    MeasurableConditionCardCondition ω S n (primesInProof_14 a θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst (α, τ)
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [primesInProof_14, hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [primesInProof_14, hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb (α, τ) i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb (α, τ) i μ)
  · have e : Fintype.card ((σ ⊕ σ) × (L ≃ₐ[ℚ] L)) = 2 * Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]; ring
    rw [e]; push_cast; exact hσ

open Classical in
theorem lamInProof_38 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) (hω : w.subalgebraInProof ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (realInProof_31 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) :
    w.lamInProof ω S n a (eqvInProof_8 w X) := by
  obtain ⟨hA, hcard, differentiableOnEqExp⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (eqvInProof_8 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X α.1 o) = α.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, differentiableOnEqExp P hP, ?_⟩⟩
  have hSp : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with hQEqAdd
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (realInProof_31 α P hP) (Nat.ceil_le.2 (hbig α P hP))
  obtain ⟨E, hE⟩ := w.zModGt_4 hSp n Q hPQ hQ X hX
  have hAevalGtElim : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have hCardIdentity_19 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ rankLeMinpoly S := by
    rw [div_le_iff₀ hAevalGtElim, ZeroFreeHalfPlane.rankLeMinpoly, inv_pow]
    have hValueNonneg_28 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left hCardIdentity_19 (inv_nonneg.2 hValueNonneg_28.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans hErrBound

open Classical in
theorem lamGt_20 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {Z : MixedSampleSpace → (α : σ) → expIdentity w.D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity w.D (q' α)} (setoidInProof_19 : IsUniformLocal (pairVariables Z X')) :
    w.lamInProof ω S n (primesInProof_14 a θ) (eqvInProof_8 w fun γ o => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hCardEqBy_7 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ := by
    rintro (α | α) P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := hbig α P hP
        _ = q' α * 1 := (mul_one _).symm
        _ ≤ q' α * S ^ 20 := mul_le_mul_of_nonneg_left hValueNonneg_28 h0
        _ ≤ q α := hqqImpl α
    · exact hbig α P hP
  have elimSym_2 : w.MatrixPosCardBitsData ω S n (Sum.elim q q') := fun γ => by
    cases γ with
    | inl α => exact hq α
    | inr α => exact hq' α
  have realInProof_31 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ P hP => by
    have hf := (elimSym_2 γ).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have hSumMemRange := pow_pos hP0 n
    have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by
      calc ((P : ℕ) : ℝ) ^ n = ((P : ℕ) : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := mul_le_mul_of_nonneg_left (by linarith) hSumMemRange.le
        _ = 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by ring
    have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((Sum.elim q q' γ : ℕ) : ℝ) := by
      push_cast; exact h4.trans hf
    exact_mod_cast h5
  have hU : IsUniformLocal fun o γ => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o := ArithmeticCondition.submoduleIndepEquivGt_3 setoidInProof_19
  convert lamInProof_38 (σ := σ ⊕ σ) (a := primesInProof_14 a θ) (q := Sum.elim q q')
    (X := fun γ o => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o) hS hreg.2.1 (elimGt_15 ha hσ θ) realInProof_31 hCardEqBy_7 (by convert hU)

end ArtinLSeries.GaloisConjugateShifts.CurryArrowCongrTheory
