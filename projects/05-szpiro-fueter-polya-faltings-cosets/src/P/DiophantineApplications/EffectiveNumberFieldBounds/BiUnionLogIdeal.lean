module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain

open scoped Classical in
private theorem logIdealBound_13 {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    logIdeal_2 (Y.biUnion f) ≤ ∑ y ∈ Y, logIdeal_2 (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [logIdeal_2]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (logIdealBound _ _).trans (add_le_add le_rfl ih)

theorem biUnionLogIdeal : NumberFieldHeightOneSpectrum_12 := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion heightOneSpectrum, ?_, fun v hvImpl y hy hy0 ↦ ?_⟩
  · calc logIdeal_2 (Y.biUnion heightOneSpectrum)
        ≤ ∑ y ∈ Y, logIdeal_2 (heightOneSpectrum y) := logIdealBound_13 Y heightOneSpectrum
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (logIdealLeMul y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact hvImpl (Finset.mem_biUnion.mpr ⟨y, hy, (valuationIff_6 hy0).mpr h⟩)

end Corollaries.EffectiveNumberFieldBounds
