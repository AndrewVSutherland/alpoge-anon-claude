module

public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityBound
public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityEqZero

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace FiniteSingletonToExtTheory

theorem isRatInProof_7 {y : h.W.M.F} (hy : h.RangeStepCondition y) (A : ℝ≥0) : h.RangeStepCondition (y.truncate A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [L2Filtration.stepIdentity]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [L2Filtration.stepIdentity]
    split_ifs
    · exact SubmoduleSystem.GeneratedBy.top _
    · exact hy.2 a
    · exact SubmoduleSystem.GeneratedBy.bot _

theorem evalEqZero_20 : h.RangeStepCondition (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [L2Filtration.stepEqBot]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [L2Filtration.stepEqBot]
    split_ifs
    · exact SubmoduleSystem.GeneratedBy.top _
    · exact SubmoduleSystem.GeneratedBy.bot _

theorem supportMonomialToExt {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.RangeStepCondition (z v)) (b : ℕ) : h.W.IsStepGenerated (subInProof_38 h z b) :=
  OptionEquivSumPUnitIffTrueTheory.supportMonomial_9 h.toExt _ fun p => (hf p.1).2 _

theorem ordNonneg : 0 ≤ h.W.M.mass := by
  have h1 : FiniteMassSubmoduleSystem.rank (⊥ : h.W.M.Sub Unit) ≤ FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone bot_le
  rw [FiniteMassSubmoduleSystem.rank_bot] at h1
  exact h1

theorem subLeCard_11 {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (S ⊓ T) ≤ Fintype.card ι * h.W.M.mass := by
  have h0 : FiniteMassSubmoduleSystem.rank (⊥ : h.W.M.Sub ι) ≤ FiniteMassSubmoduleSystem.rank (S ⊓ T) := FiniteMassSubmoduleSystem.strictMono_rank.monotone bot_le
  have h1 : FiniteMassSubmoduleSystem.rank S ≤ FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub ι) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
  rw [FiniteMassSubmoduleSystem.rank_bot] at h0
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass] at h1
  linarith

end FiniteSingletonToExtTheory

open FiniteSingletonToExtTheory in
theorem matrixIdentityBound_8 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.SupportMonomialDataMatrixExtData k), E.H ≤ H → E.subalgebraMvPolynomial (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.RangeStepCondition (z v)) → -C ≤ matrixIdentity_10 h E (artinLSeriesSubring h z 1) 1 := by
  obtain ⟨C₁, hC₁, hstepImpl⟩ := matrixIdentityBound_4 h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.mass with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (ordNonneg h)
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ hl2Impl), ?_⟩
  intro E hE h₀ z hz
  have hzcImpl : ∀ v, h.RangeStepCondition (artinLSeriesSubring h z 1 v) := fun v => isRatInProof_7 h (hz v) _
  have h3 := hstepImpl E hE h₀ 1 le_rfl (artinLSeriesSubring h z 1) (fun _ => (0 : h.W.M.F)) (supportMonomialToExt h _ hzcImpl 1)
    (supportMonomialToExt h _ (fun _ => evalEqZero_20 h) 1)
  rw [IteSelfBotTheory.matrixIdentityEqZero_2 h E h₀] at h3
  have hA := subLeCard_11 h (subInProof_38 h (artinLSeriesSubring h z 1) 1) (subInProof_38 h (fun _ => (0 : h.W.M.F)) 1)
  have hB := subLeCard_11 h (subInProof_38 h (fun _ => (0 : h.W.M.F)) 1) (subInProof_38 h (artinLSeriesSubring h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z 1) 1) - FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z 1) 1 ⊓ subInProof_38 h (fun _ => (0 : h.W.M.F)) 1)) +
      (FiniteMassSubmoduleSystem.rank (subInProof_38 h (fun _ => (0 : h.W.M.F)) 1) -
        FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z 1) 1 ⊓ subInProof_38 h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
