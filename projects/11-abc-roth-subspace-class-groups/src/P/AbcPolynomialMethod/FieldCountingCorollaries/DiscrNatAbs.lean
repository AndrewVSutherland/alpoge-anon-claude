import P.AbcPolynomialMethod.FieldCountingCorollaries.ClassGroupTorsionWithCondition
import P.AbcPolynomialMethod.FieldCountingCorollaries.Rep

section

noncomputable section
open NumberField Module CountingFields

namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6

theorem discrNatAbs_4 : ClassGroupTorsionWithCondition := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.adjoinSimpleNeZero l c,
        CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.algebraMapGen _ l c⟩)
    (fun i j h => CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_2.iEqJ_5 l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
