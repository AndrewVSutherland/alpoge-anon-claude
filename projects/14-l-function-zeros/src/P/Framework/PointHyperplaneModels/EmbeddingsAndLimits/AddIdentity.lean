module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem nullIciLe {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, jointRankMeasure x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), measureEqRel_2, RealValuedLattice.relEqZero (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem integralEqIffOfAeLeIntegrableGtEq {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) :
    x.rankMeasure = y.rankMeasure := by
  have hle : ∀ᵐ p ∂jointRankMeasure x y, 0 ≤ p.2 - p.1 := (nullIciLe h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (jointRankMeasure x y) :=
    (integrableGtMeasure_2 x y).sub (integrableGt_2 x y)
  have h0 : ∫ p, (p.2 - p.1) ∂jointRankMeasure x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrableGtMeasure_2 x y) (integrableGt_2 x y), ← measureIdentity_7, ← measureIdentity_6]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← map_fst_jointRankMeasure x y, ← map_snd_jointRankMeasure x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem stepBoundInProof_5 {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [stepEqIcc, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem addIdentity_180 {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : z.rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [← measureIdentity_9]
  exact (integralEqIffOfAeLeIntegrableGtEq (stepBoundInProof_5 h) (by rwa [addIdentity])).symm

end L2Filtration
end ArithmeticProofFramework
