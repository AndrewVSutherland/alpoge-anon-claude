module

public import P.DiophantineApplications.SphereLatticePoints.EtaleCoordinates
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
open UnitAddTorus MeasureTheory

namespace MFourierImageCondition

theorem mFourierIdentity_3 {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem isProbabilityMeasureVolume {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem volumeIdentity_15 {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := isProbabilityMeasureVolume (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem imageIdentity_14 (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    mFourierInProof (I.image fun n => -n) a t = mFourierInProof I (fun n => a (-n)) (-t) := by
  unfold mFourierInProof
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hvImpl : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [hvImpl, mFourierIdentity_3]

end MFourierImageCondition

open MFourierImageCondition in
theorem volumeMeasure_2 : MFourierImageCondition := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨volumeIdentity_15⟩
  simp_rw [imageIdentity_14]
  exact integral_neg_eq_self (fun t => ‖mFourierInProof I (fun n => a (-n)) t‖ ^ 8) volume

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
