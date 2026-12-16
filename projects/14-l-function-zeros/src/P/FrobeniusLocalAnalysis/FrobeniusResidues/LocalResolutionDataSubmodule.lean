module

public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.RightInvLeftInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleIndepToFunGt_3 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : MixedSampleSpace → A}
    {Y : MixedSampleSpace → B} {T : MixedSampleSpace → C} {H : MixedSampleSpace → D} (h : IsUniformLocal fun ω => ((X ω, Y ω, T ω), H ω)) :
    IsUniformLocal fun ω => (X ω, Y ω, H ω, T ω) :=
  ExportDependsOnTheory.submoduleIndep h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem matrixLeAdd_9 {V : Type*} [MetricSpace V] [RadialMetricAction V] [IsCompleteCAT0 V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |conePairing F B - M| ≤ δ) (hN : radius F ≤ N) : conePairing A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (RadialMetricAction.matrixLeDist_2 F A B)
  have h2 := abs_le.1 hm
  have h3 : radius F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((RadialMetricAction.valueNonneg F).trans hN)
  rw [RadialMetricAction.matrixIdentity A F]
  linarith [h1.2, h2.2]

theorem localResolutionDataSubmodule_7 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ν → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (T : ν → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, Y ω, fun z => T z ω)) → radius (E.S.repEqZero X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) (E.S.repEqZero X) ≤
        rangeIoi_6 m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr hreImpl hs f₁ f₂ f₃ f₄ fb r₀ r₁ normLeC maxInProof_119 maxInProof_124 hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr hreImpl hs f₁ f₂ f₃ f₄ fb r₀ r₁ normLeC maxInProof_119 maxInProof_124
    (submoduleIndepToFunGt_3 hH)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : radius (E.S.repEqZero X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [RadialMetricAction.valueNonneg (E.S.repEqZero X)]
  have key := matrixLeAdd_9 _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have hZ0 : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have conjInProof_6 : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have finsuppSingle_53 : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right conjInProof_6 (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, finsuppSingle_53]

end ArtinLSeries.LocalResolutionData.RightInvLeftInvTheory

end
