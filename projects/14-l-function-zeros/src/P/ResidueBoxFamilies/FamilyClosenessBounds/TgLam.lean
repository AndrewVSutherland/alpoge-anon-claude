module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem measurableCondition_74 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem smulApplySmulEqMul_13 {grImpl : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (t : ℝ≥0) :
    grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem lamInProof_39 (H : IndepCondition w sc grImpl q q' p g g' top lam) :
    (∃ ζ : NeZeroFamZModCellData w sc q p, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc q ((1 - lam) • g'), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧
      (∃ ζ : NeZeroFamZModCellData w sc q' ((1 - lam) • g), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc q' ((1 - lam) • g'), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧
      (∃ ζ : NeZeroFamZModCellData w sc q ((1 - lam) • g), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) := by
  obtain ⟨sp, sg, leAddSelf, -⟩ := H.of_applyInProof
  obtain ⟨evalEqSuccAbove, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.subalgebraBound_2 j μ) (by positivity)
  have submoduleAddSubmonoid := H.logInProof_10 p sp evalEqSuccAbove hp
  have finiteSet_14 := H.logInProof_10 _ (measurableCondition_74 leAddSelf (1 - lam)) (smulApplySmulEqMul_13 tg' (1 - lam)) hg'
  have subringMvPolynomial := H.logInProof_10 _ (measurableCondition_74 sg (1 - lam)) (smulApplySmulEqMul_13 tg (1 - lam)) hg
  exact ⟨submoduleAddSubmonoid.2.1, finiteSet_14.2.1, subringMvPolynomial.2.2, finiteSet_14.2.2, subringMvPolynomial.2.1⟩

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
