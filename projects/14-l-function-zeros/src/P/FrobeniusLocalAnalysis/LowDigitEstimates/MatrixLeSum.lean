module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.LocalResolutionDataMatrix3
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataMatrix
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixLeSum2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataMatrix : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)) (W' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m s (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q' i)) →
      (∀ i, E.MatrixPosCardBitsData m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q'' i)) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W → E.LocalResolutionDataCondition W' →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W' i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c q'' W')) + (E.Z ^ k)⁻¹ :=
  MulInvIsGaloisTheory.localResolutionDataMatrix_8

theorem existsSubgroupMvPolynomial : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : MeasurableBddAboveCarrier L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i))
      (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), G = 1 ∨ G = matrixInProof_183 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m s (q i)) → (∀ i, E.MatrixPosCardBitsData m s (q' i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q' W)) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := finrankBoundBound (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := MulInvIsGaloisTheory.localResolutionDataMatrix_7 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX hfW flagInProof hSumMemSupport hsWImpl hRatFuncEqHahnSeries hjW
    hres => ?_⟩
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hPowIdentity_342 : ∀ k₀ ≤ max k₁ k₂, E.NeZeroSubmoduleCondition m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    NeZeroSubmoduleCondition.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ1 hk)) flagInProof
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => hfW i) (fun i => hfX i)
      (fun _ => hPowIdentity_342 k₁ (le_max_left _ _)) hsWImpl hSumMemSupport hjW hRatFuncEqHahnSeries fun i => ?_
    have h1 : E.submoduleExpIdentity_6 1 r X i = E.finrankBound r (X i) := by
      funext ω
      simp [submoduleExpIdentity_6, Matrix.one_apply]
    have hτ := E.sc.valuePos_2
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX hfW (hPowIdentity_342 k₂ (le_max_right _ _))
      hSumMemSupport hsWImpl hRatFuncEqHahnSeries hjW hres

theorem matrixLeSum_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.LocalResolutionDataCondition X →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q X)) (E.S.polynomialIdentity (E.spanUniv c q X)) ≤ ∑ i, rangeIoi_6 m (c i) + (E.Z ^ k)⁻¹ :=
  MulInvIsGaloisTheory.matrixLeSum_4

end ArtinLSeries.LocalResolutionData

end
