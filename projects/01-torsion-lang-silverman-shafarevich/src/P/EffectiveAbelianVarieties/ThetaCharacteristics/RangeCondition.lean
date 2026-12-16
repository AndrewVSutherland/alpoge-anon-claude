import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

def RangeCondition_17 (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem addSubgroupIffMul {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have tendstoGtAtTop : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff tendstoGtAtTop, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem subIffRangeCondition {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (natDegreeEqEval ((ixImpl g r).symm b) - natDegreeEqEval ((ixImpl g r).symm a)) ∈ submoduleInProof_19 (Fin g) ↔ RangeCondition_17 g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (addSubgroupIffMul (((ixImpl g r).symm b).1 i) (((ixImpl g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (addSubgroupIffMul (((ixImpl g r).symm b).2 i) (((ixImpl g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem computablePredGtRangeCondition : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => RangeCondition_17 x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold RangeCondition_17
  refine affineHeightIdeal.computablePredGt_3 ?_ (by fun_prop)
  exact affineHeightIdeal.computablePredGt_2 (affineHeightIdeal.computablePredGt_8 (by fun_prop) (by fun_prop)) (affineHeightIdeal.computablePredGt_8 (by fun_prop) (by fun_prop))

end ThetaConstants.K

end
