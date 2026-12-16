module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.PrimesZModIdentity
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.PropDecidableHceil
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.SubmoduleExpIdentityConditionSplit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem elimInProof_142 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    MeasurableConditionCardCondition ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).1 (α, g)
    · show MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0)
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).2 (α, g) m μ
    · show (((0 : ℕ → ℝ → ℝ≥0) m μ : ℝ≥0) : ℝ) ≤ S
      simpa using hS
  · rw [Fintype.card_prod] at hσ
    rw [Fintype.card_prod, Fintype.card_sum]
    push_cast at hσ ⊢
    have e : ((Fintype.card σ : ℝ) + Fintype.card σ) * Fintype.card (L ≃ₐ[ℚ] L) =
        2 * ((Fintype.card σ : ℝ) * Fintype.card (L ≃ₐ[ℚ] L)) := by ring
    rw [e]; exact hσ

theorem elimInProof_163 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    MeasurableConditionCardCondition ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) (fun α => a P (α, i.2)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · show MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0)
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact (ha.1 P hP).1 (α, g)
  · rcases i with ⟨α | α, g⟩
    · show (((0 : ℕ → ℝ → ℝ≥0) m μ : ℝ≥0) : ℝ) ≤ S
      simpa using hS
    · exact (ha.1 P hP).2 (α, g) m μ
  · rw [Fintype.card_prod] at hσ
    rw [Fintype.card_prod, Fintype.card_sum]
    push_cast at hσ ⊢
    have e : ((Fintype.card σ : ℝ) + Fintype.card σ) * Fintype.card (L ≃ₐ[ℚ] L) =
        2 * ((Fintype.card σ : ℝ) * Fintype.card (L ≃ₐ[ℚ] L)) := by ring
    rw [e]; exact hσ

open Classical in
theorem SubmoduleExpIdentityCondition.restrictImpl_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : SubmoduleExpIdentityCondition w ω S n a q B e) :
    SubmoduleExpIdentityCondition w ω S n a q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hPowEqPowLePowRight_183 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
  have hG : S ^ 30 ≤ G := hPowEqPowLePowRight_183.trans hreg.1.2.1
  have hPowLeA : 0 ≤ S ^ 30 := by positivity
  have hToSubringIdentity : 1 / S ≤ 1 := by rw [div_le_one (by linarith)]; exact hS1
  have hspImpl := SubmoduleExpIdentityCondition.split hreg ha hσ hq hq' hqqImpl hbig (θ := 0) (by simp only [NNReal.coe_zero]; linarith)
    (by linarith) (by linarith) h
  simp only [min_zero, tsub_zero] at hspImpl
  have hMulMemAdjoin := SubmoduleExpIdentityCondition.swap (a := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (a' := a) (elimInProof_163 ha hσ) hspImpl
  have elimSym_2 : w.MatrixPosCardBitsData ω S n (Sum.elim q' q) := fun x => by
    cases x with
    | inl α => exact hq' α
    | inr α => exact hq α
  have hContainsSpecialLinearEqHP : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q' q γ := by
    rintro (α | α) P hP
    · exact hbig α P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := hbig α P hP
        _ ≤ q' α * S ^ 20 := le_mul_of_one_le_right h0 hValueNonneg_28
        _ ≤ q α := hqqImpl α
  have hd := SubmoduleExpIdentityCondition.drop hreg (a := a) (a' := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (elimInProof_142 ha hσ) elimSym_2
    hContainsSpecialLinearEqHP (by linarith) (by linarith) hMulMemAdjoin
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]
  exact hd

end ArtinLSeries.GaloisConjugateShifts
