module

public import P.Framework.SubmoduleSystems.CAT0Geometry.AddBound
import P.Framework.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open RealValuedLattice ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

structure MeasureMassUnivIntegrableData (F G : L2Point L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.integralIdentity - G.integralIdentity
  maxIdentity_2 : ∀ r, shiftedRelativeRank F G r = ∫ a, max (a - r) 0 ∂μ

theorem existsMassInt (F G : L2Point L) : ∃ μ, MeasureMassUnivIntegrableData F G μ := by
  obtain ⟨μ, hm, hi, he, hl⟩ := IntegrableConstIsFiniteMeasureTheory.univEqENNReal_2 (convexOnIci F G) (tendstoAtTop_11 F G)
    (tendstoGtRank F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace MeasureMassUnivIntegrableData
variable {F G : L2Point L} {μ : Measure ℝ} (h : MeasureMassUnivIntegrableData F G μ)
include h

theorem isFiniteMeasureInProof_2 : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem realEqRank : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal ShiftLattice.rankNonneg]

theorem maxIdentity_15 (r : ℝ) : shiftedRelativeRank G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasureInProof_2
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.realEqRank, ← h.maxIdentity_2, integralIdentityIdentity_17 F G r]
  ring

theorem integrableEqIntegral_2 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ l2Dist (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasureInProof_2
  have e (r : ℝ) : shiftedRelativeRank (F.shift s) G r + shiftedRelativeRank G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : shiftedRelativeRank (F.shift s) G r = shiftedRelativeRank F G (r - s) := by
      simp only [shiftedRelativeRank, shiftIdentity_2]
      rw [← ShiftLattice.relIdentity_14 s F.pt, ← ShiftLattice.shift_add, add_sub_cancel]
    have e2 : shiftedRelativeRank G (F.shift s) r = shiftedRelativeRank G F (r + s) := by
      simp only [shiftedRelativeRank, shiftIdentity_2, ← ShiftLattice.shift_add]
    rw [e1, e2, h.maxIdentity_2, h.maxIdentity_15]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := IntegrableConstIsFiniteMeasureTheory.integrableEqIoi (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((integrableOnIoi_2 _ G).add
      (integrableOnIoi_2 G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [L2Point.powEqIoi_2, hq]; simp only [e]⟩

theorem integrableGtMeasure_5 : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.integrableEqIntegral_2 0).1

theorem powEqIoi_2 : l2Dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := L2Point.ext (by simp [ShiftLattice.shiftEqA])
  simpa [e] using (h.integrableEqIntegral_2 0).2

end MeasureMassUnivIntegrableData

theorem shiftEqIntegralIdentity (s : ℝ) (F G : L2Point L) :
    l2Dist (F.shift s) G ^ 2 = l2Dist F G ^ 2 + 2 * s * (F.integralIdentity - G.integralIdentity) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  have := h.isFiniteMeasureInProof_2
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.integrableEqIntegral_2 s).2, h.powEqIoi_2, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.integrableGtMeasure_5.add j) (integrable_const _),
    integral_add h.integrableGtMeasure_5 j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.realEqRank]
  ring

theorem rankBound_4 (F G : L2Point L) : rankDistance F.pt G.pt ≤ √(rank L) * l2Dist F G := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  have := h.isFiniteMeasureInProof_2
  have hd : rankDistance F.pt G.pt = shiftedRelativeRank F G 0 + shiftedRelativeRank G F 0 := by
    simp only [shiftedRelativeRank, ShiftLattice.shiftEqA, rankDistance, RealValuedLattice.rel]
    rw [inf_comm G.pt]; linarith [RealValuedLattice.val_sup_add_val_inf F.pt G.pt]
  rw [hd, h.maxIdentity_2, h.maxIdentity_15, ← integral_add (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume h.integrable 0)
    (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (IntegrableConstIsFiniteMeasureTheory.integralLeReal (X := fun a => a) h.integrable h.integrableGtMeasure_5).trans_eq ?_
  rw [h.realEqRank, ← h.powEqIoi_2, Real.sqrt_sq (valueNonneg_85 F G)]

theorem rankBound_6 {F G : L2Point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : shiftedRelativeRank F G δ = 0)
    (h₂ : shiftedRelativeRank G F δ = 0) :
    l2Dist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  have := h.isFiniteMeasureInProof_2
  have z1Impl := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume h.integrable δ)).1 ((h.maxIdentity_2 δ).symm.trans h₁)
  have z2Impl := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (X := fun a => -a) h.integrable.neg δ)).1 ((h.maxIdentity_15 δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [z1Impl, z2Impl] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (valueNonneg_85 F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.powEqIoi_2, mul_pow, Real.sq_sqrt ShiftLattice.rankNonneg, ← h.realEqRank]
  exact (integral_mono_ae h.integrableGtMeasure_5 (integrable_const _) hb).trans_eq (by simp [mul_comm])

end L2Point
end ArithmeticProofFramework
