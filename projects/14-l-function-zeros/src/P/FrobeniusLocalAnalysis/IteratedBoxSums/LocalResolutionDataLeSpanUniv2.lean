module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.INotMem
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionDataLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeSpanUniv (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval (REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval ((REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F) ⊞₂ REqIsGaloisTheory_2.spanUniv_18 F)) := by
  intro k
  obtain ⟨k1Impl, c1, h1⟩ := UnivNonemptyIffREqTheory.localResolutionDataLeMatrix_2 hH (k + 1)
  obtain ⟨k2Impl, c2, h2⟩ := UnivNonemptyIffREqTheory.localResolutionDataLeSpanUniv_4 hH (k + 1)
  refine ⟨max k1Impl k2Impl, max c1 c2, ?_⟩
  intro E hE F hF
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hByIdentity_50 : ∀ {m r : ℕ} {a : MeasurableBddAboveCarrier L} {δ δ' : ℝ}, δ ≤ δ' → E.NeZeroSubmoduleCondition m r δ a → E.NeZeroSubmoduleCondition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 e3Impl e4 e5
    exact (h q q' X X' e1 e2 e3Impl e4 e5).trans hδ
  have adjoinEqZero : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (hByIdentity_50 (adjoinEqZero (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (hByIdentity_50 (adjoinEqZero (le_max_right _ _)) hF)
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.hValuePos
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h1Impl : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
