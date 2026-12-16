import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

open MeasureTheory
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

theorem hELoc : NeZeroSubmoduleCondition_9 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have h1 : ResidueGeometry.Loc (E α) := ResidueGeometry.Loc.comp hE.1.1 (fun v => v α)
  have h2 : ResidueGeometry.Loc (E' α) := ResidueGeometry.Loc.comp hEImpl.1.1 (fun v => v α)
  have hloc : ResidueGeometry.Loc (fun ω => E α ω - E' α ω) := (h1.evalEqZero h2).comp (fun x => x.1 - x.2)
  have binEntropyBound := ResidueGeometry.binEntropyBound_2 hloc 0
  rw [ZMod.card] at binEntropyBound
  set r := ResidueGeometry.eventProbability (fun ω => E α ω - E' α ω ≠ 0) with aevalCoeff_6
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ ResidueGeometry.productUniformMeasure.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ ResidueGeometry.eventProbability (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          ResidueGeometry.eventProbability (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEImpl.2
  have submoduleDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have differentiableOnEqExp : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr differentiableOnEqExp
  linarith

end Arithmetic.E.elimInr
