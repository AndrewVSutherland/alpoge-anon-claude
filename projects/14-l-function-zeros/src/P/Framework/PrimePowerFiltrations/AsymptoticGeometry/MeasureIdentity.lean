module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

import P.Framework.GaussianModels.StepRankIntegrals.MeasureExtOfIciEq

@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory

open RadialMetricAction L2Filtration

variable {L : Type*} [CompleteRankLattice L] {n n' x y : L2Filtration L}

theorem measureIdentity_31 (x y : L2Filtration L) : (x ⊓ y).rankMeasure = (jointRankMeasure x y).map fun p => min p.1 p.2 := by
  refine measureExtOfIciEq _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], jointRankMeasure_Ici_prod_Ici]; rfl
theorem maxEqNatAbs (x y : L2Filtration L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂jointRankMeasure x y = y.firstMoment - (x.shift r ⊓ y).firstMoment := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
    (memLpGtMeasure_2 x y).integrable one_le_two
  rw [L2Filtration.firstMoment, L2Filtration.firstMoment, measureIdentity_31, measureIdentity_19, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← map_snd_jointRankMeasure x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((memLpGtMeasure x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem addIdentity_454 (h : IsOpposite n n') (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).firstMoment = (x ⊓ y).firstMoment + n.firstMoment := by
  have e1 := cardBound_15 (le_inf (boxInclusion inf_le_left le_rfl) (boxInclusion inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := cardBound_15 (le_inf
    (by simpa [h.xIdentity_4 hx] using boxInclusion (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.xIdentity_4 hy] using boxInclusion (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [addIdentity] at e1 e2; linarith [h.eNNRealLeBall]
theorem natAbsInProof_13 (hx : PairingsCancelOnSteps n n' x) (r : ℝ) : PairingsCancelOnSteps n n' (x.shift r) :=
  fun a => hx (a - r)
theorem measureIdentity_24 (h : IsOpposite n n') (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) :
    ((jointRankMeasure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (jointRankMeasure x y).map fun q => q.1 - q.2 := by
  rw [measureIdentity_8 (y ⊞₂ n), measureIdentity_8 y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : L2Filtration L) : Integrable id ((jointRankMeasure u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((memLpGtMeasure_2 u v).integrable one_le_two).sub ((memLpGtMeasure u v).integrable one_le_two))
  refine IntegrableConstIsFiniteMeasureTheory.measureExtOfIciEq_2 (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    maxEqNatAbs, maxEqNatAbs, ← natAbsIdentity_2, addIdentity_454 h (natAbsInProof_13 hy r) hx,
    addIdentity]; ring

end ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
