module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.BinEntropyBound
public import P.GaloisReductionEstimates.LocalResidueTowers.Add
public import P.GaloisReductionEstimates.LocalResidueTowers.MvPolynomialEqAeval
public import P.GaloisReductionEstimates.LocalResidueTowers.MvPolynomialEqLam
public import P.GaloisReductionEstimates.LocalResidueTowers.ExpIdentityCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeUnivErase_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval F.spanUniv_14) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval F.univErase_2) := by
  intro k
  obtain ⟨k1Impl, c1, h1⟩ := IsGaloisBigOperatorsTheory_2.binEntropyBound hH (k + 2)
  obtain ⟨k2Impl, c2, h2⟩ := IsGaloisBigOperatorsTheory_2.add hH (k + 2)
  obtain ⟨k3, c3Impl, h3⟩ := IsGaloisBigOperatorsTheory_2.mvPolynomialEqLam hH (k + 2)
  refine ⟨max k1Impl (max k2Impl k3), max c1 (max c2 c3Impl), ?_⟩
  intro E hE F hF
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hByIdentity_50 : ∀ {m r : ℕ} {a : MeasurableBddAboveCarrier L} {δ δ' : ℝ}, δ ≤ δ' → E.NeZeroSubmoduleCondition m r δ a → E.NeZeroSubmoduleCondition m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 e3Impl e4 e5
    exact (h q q' X X' e1 e2 e3Impl e4 e5).trans hδ
  have adjoinEqZero : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, hExpSymNonneg⟩ := LocalImpl.ZeroEmodSubEmodTheory.NatCastDivCoeCastSuccTheory.injectiveGt_6 F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (hByIdentity_50 (adjoinEqZero (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (hByIdentity_50 (adjoinEqZero (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf hExpSymNonneg
  have e3Impl := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (hByIdentity_50 (adjoinEqZero (le_max_of_le_right (le_max_right _ _))) hF)
  rw [IsGaloisBigOperatorsTheory_2.mvPolynomialEqAeval_4 F C hC hCf hExpSymNonneg] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.hValuePos
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have h1Impl : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ArtinLSeries.LocalResolutionData

end
