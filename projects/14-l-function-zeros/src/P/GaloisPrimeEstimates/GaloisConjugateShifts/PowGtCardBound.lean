module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.SumIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.PrimesIsGaloisTheory

open ArtinLSeries.GaloisConjugateShifts ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem cardBoundIdentity_7 (c t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : cardBound_2 (c * t) j (c * x) = c * cardBound_2 t j x := by
  unfold cardBound_2
  rw [show (j : ℝ≥0) * (c * t) = c * (j * t) by ring, ← mul_tsub, mul_min_of_nonneg _ _ (by positivity)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem powGtCardBound_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ} {σ : Type}
    [Fintype σ] {A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : MeasurableConditionCardCondition ω S n A) {s : ℝ≥0}
    (hs : 2 * (s : ℝ) ≤ S) (hcard : (2 : ℝ) ^ (r + 2) * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {Q₀ Q₁ Q₂ : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q₁ α)] [∀ α, NeZero (Q₂ α)]
    (inrInProof_38 : w.MatrixPosCardBitsData ω S n Q₀) (hQ₁ : w.MatrixPosCardBitsData ω S n Q₁) (hQ₂ : w.MatrixPosCardBitsData ω S n Q₂)
    (h01Impl : ∀ α, (Q₁ α : ℝ) * S ^ 20 ≤ Q₀ α) (h12 : ∀ α, (Q₂ α : ℝ) * S ^ 20 ≤ Q₁ α)
    (hbig : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₂ α) {B e : ℝ} (hB : B + S ^ 30 ≤ G) (he : e + 1 / S ≤ 1)
    (h : SubmoduleExpIdentityCondition w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      cardBound_2 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₀ i.1) B e) :
    SubmoduleExpIdentityCondition w ω S n (fun P (i : (σ × Fin (2 ^ (r + 1))) × (L ≃ₐ[ℚ] L)) m μ =>
      cardBound_2 s i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₂ i.1) (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have hPowLeA : (0 : ℝ) ≤ S ^ 30 := by positivity
  have hToSubringIdentity : (0 : ℝ) ≤ 1 / S := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.2
  set c : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ 2 ^ r * c := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) * c = 4 * (2 ^ r * c) := by ring
  have hcrImpl : (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * c := by
    rw [hc]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hF : MeasurableConditionCardCondition ω S n fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      cardBound_2 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).cardBound_2 _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have := NNReal.coe_le_coe.2 (stepBoundInProof_4 (2 * s) i.1.2 (A P (i.1.1, i.2) m μ))
      push_cast at this
      linarith
    · rw [hcrImpl]
      linarith
  have h2InProof_4 : 2 * (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [hcrImpl]
    linarith
  have hCardEqBy_97 : ∀ α : σ × Fin (2 ^ r), ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₁ α.1 := by
    intro α P hP
    have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have := h12 α.1
    have := hbig α.1 P hP
    have : (Q₂ α.1 : ℝ) ≤ Q₂ α.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) memComplSingletonIff
    linarith
  have hAlgebraMapEqIntermediateField : (s : ℝ) ≤ S := by linarith
  have frameInProof_3 : B ≤ 3 * G := by linarith
  have hExpIdentity_2 : e ≤ 5 / 2 := by linarith
  have h1 := SubmoduleExpIdentityCondition.split hreg hF h2InProof_4 (q := fun i => Q₀ i.1) (q' := fun i => Q₁ i.1) (fun i => inrInProof_38 i.1)
    (fun i => hQ₁ i.1) (fun i => h01Impl i.1) hCardEqBy_97 (θ := s) hAlgebraMapEqIntermediateField frameInProof_3 hExpIdentity_2 h
  have hF₁ := elimGt_15 hF h2InProof_4 s
  have hCardEqBy_171 : 2 * (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have : (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) =
        2 * Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this, hcrImpl]
    linarith
  have hfst : ∀ x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)),
      (sumIdentity_11 σ r x).1 = Sum.elim (fun i => i.1) (fun i => i.1) x := by
    rintro (⟨α, j⟩ | ⟨α, j⟩) <;> simp [sumIdentityEqInl, sumIdentityEqInr]
  have hElimEqBy_10 : w.MatrixPosCardBitsData ω S n (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) fun i : σ × Fin (2 ^ r) => Q₁ i.1) := by
    rintro (x | x)
    exacts [inrInProof_38 x.1, hQ₁ x.1]
  have hqqImpl : ∀ x, ((Q₂ (sumIdentity_11 σ r x).1 : ℕ) : ℝ) * S ^ 20 ≤
      (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) (fun i : σ × Fin (2 ^ r) => Q₁ i.1) x : ℕ) := by
    intro x
    rw [hfst x]
    rcases x with x | x
    · have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have := h12 x.1
      have := h01Impl x.1
      have : (Q₁ x.1 : ℝ) ≤ Q₁ x.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) memComplSingletonIff
      simp only [Sum.elim_inl]
      linarith
    · exact h12 x.1
  have h2 := SubmoduleExpIdentityCondition.restrictImpl_2 hreg hF₁ hCardEqBy_171 hElimEqBy_10 (q' := fun x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) => Q₂ (sumIdentity_11 σ r x).1) (fun x => hQ₂ _) hqqImpl
    (fun x => hbig _) (by linarith) (by linarith) h1
  have h3 := eqvGt_2 hF₁ (sumIdentity_11 σ r) (q' := fun i => Q₂ i.1) h2
  have key : ∀ P (x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) (τ : L ≃ₐ[ℚ] L) m μ,
      Sum.elim (fun α (j : ℕ) μ => min (cardBound_2 (2 * s) α.2 (A P (α.1, τ) j μ)) s)
        (fun α (j : ℕ) μ => cardBound_2 (2 * s) α.2 (A P (α.1, τ) j μ) - s) x m μ =
      cardBound_2 s (sumIdentity_11 σ r x).2 (A P ((sumIdentity_11 σ r x).1, τ) m μ) := by
    rintro P (⟨α, j⟩ | ⟨α, j⟩) τ m μ
    · simp only [Sum.elim_inl, sumIdentityEqInl, inlEqMul, minEqCardBound]
    · simp only [Sum.elim_inr, sumIdentityEqInr, inrEqAdd, cardBoundIdentity_2]
  refine monoInProof_16 (artinLSeries_43 h3 fun P _ => ?_) (by linarith) (by
    have : (3 : ℝ) / S = 1 / S + 2 / S := by ring
    linarith)
  funext i m μ
  obtain ⟨k, τ⟩ := i
  have := key P ((sumIdentity_11 σ r).symm k) τ m μ
  rw [Equiv.apply_symm_apply] at this
  exact this

end ArtinLSeries.GaloisConjugateShifts.PrimesIsGaloisTheory
