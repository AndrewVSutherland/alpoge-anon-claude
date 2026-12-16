module

public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem isFractionRingInProof_4 {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def enlargeAmbient (m : TopFormModel L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : TopFormModel L K g :=
  haveI := m.isFractionRing
  { ring := R
    ring_fg := hR
    isFractionRing := isFractionRingInProof_4 hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end TopFormModel

open TopFormModel in
theorem subalgebraSup : TopFormModelCoordCondition_3 := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.ring_fg m'.ring_fg
  refine ⟨m.enlargeAmbient _ hfg le_sup_left, m'.enlargeAmbient _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end Arithmetic.AbelianHeights
