module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MeasurableSetIciMeasureRealComplTheory
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteRankLattice L]

theorem memLpInProof_3 (C : MeasurableSpaceMeasureFinCellData Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : L2Filtration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have e : C.ν.map g = x.rankMeasure := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.hCellEqReal {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← L2Filtration.rankMeasure_Ici_eq_val_step] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := L2Filtration.memLpInProof x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem fEqSubMembership (C : MeasurableSpaceMeasureFinCellData Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : L2Filtration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.subMembership f = x ∧ C.subMembership (-f) = x' := by
  have hL := memLpInProof_3 C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact L2Filtration.ext (funext fun a => (C.subMembershipEqCell _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact L2Filtration.ext (funext fun a => (C.subMembershipEqCell _ hg.neg hn a).trans (h a).2)

end ArithmeticProofFramework.MeasurableSetIciMeasureRealComplTheory
