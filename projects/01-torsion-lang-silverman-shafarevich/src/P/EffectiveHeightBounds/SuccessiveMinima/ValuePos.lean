import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

namespace NumberFieldMatrixCondition_13

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem leCiSupFiniteRangeLe_2 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infinitePlaceInProof_2 V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem valuePos_110 (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < infinitePlaceInProof_2 V a := by
  have hVa : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hVa
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (leCiSupFiniteRangeLe_2 V a w l)

end NumberFieldMatrixCondition_13

theorem valuePos_47 : NumberFieldMatrixCondition_13 := fun _ _ _ _ _ _ _ V a =>
  ⟨NumberFieldMatrixCondition_13.leCiSupFiniteRangeLe_2 V a, NumberFieldMatrixCondition_13.valuePos_110 V a⟩

end Arithmetic.FixedDegree
