import P.EffectiveAbelianVarieties.TowerConstants.AckCondition2
import P.EffectiveAbelianVarieties.TowerConstants.TowerConstants

namespace Arithmetic.AbelianHeights

open ExplicitAbelianVarieties

private theorem towerConstantsGtG : TowerConstantsImpl id 0 fun g : ℕ => g :=
  .algebraMapIdentity .id fun _ => le_rfl

private theorem towerConstantsGtAdd {c : ℕ} (hc : c ≤ 99) : TowerConstantsImpl id 1 fun g : ℕ => g + c :=
  towerConstantsGtG.add (.const hc)

private theorem towerConstantsGtPow {c : ℕ} (hc : c ≤ 99) : TowerConstantsImpl id 1 fun g : ℕ => c ^ g :=
  (TowerConstantsImpl.const hc).pow towerConstantsGtG

private theorem towerConstantsFactorial_2 : TowerConstantsImpl id 3 factorialInProof :=
  show TowerConstantsImpl id 3 fun g => 2 ^ (g + 4) * (g + 2).factorial from
    ((TowerConstantsImpl.const (c := 2) (by decide)).pow (towerConstantsGtAdd (by decide))).mul
      (towerConstantsGtAdd (by decide)).instFactorialMax

private theorem towerConstantsGt_5 : TowerConstantsImpl id 4 fun g => denseInProof g 2 :=
  show TowerConstantsImpl id 4 fun g => (g + 1) * ((g + 1) * 2 ^ 2) ^ g from
    ((towerConstantsGtAdd (by decide)).mono (by decide)).mul
      (((towerConstantsGtAdd (by decide)).mul (.const (c := 2 ^ 2) (by decide))).pow
        (towerConstantsGtG.mono (by decide)))

private theorem towerConstantsGt_7 : TowerConstantsImpl id 9 fun g => denseInProof_4 g 2 := by
  have e := towerConstantsGt_5
  have p : TowerConstantsImpl id 5 fun g => (g + 2) ^ denseInProof g 2 :=
    ((towerConstantsGtAdd (by decide)).mono (by decide)).pow e
  have q : TowerConstantsImpl id 2 fun g : ℕ => 2 ^ g * 2 ^ g :=
    (towerConstantsGtPow (by decide)).mul (towerConstantsGtPow (by decide))
  change TowerConstantsImpl id 9 fun g => 2 ^ g * 2 ^ g * ((g + 2) ^ denseInProof g 2 *
    ((g + 2) ^ denseInProof g 2 + denseInProof g 2)) + denseInProof g 2
  exact ((q.mono (by decide)).mul ((p.mono (by decide)).mul (p.add (e.mono (by decide))))).add
    (e.mono (by decide))

private theorem towerConstantsFactorial_3 : TowerConstantsImpl id 12 factorialInProof_6 :=
  show TowerConstantsImpl id 12 fun g => 2 * ((4 ^ g + 1) * denseInProof_4 g 2).factorial from
    (TowerConstantsImpl.const (by decide)).mul
      (((((towerConstantsGtPow (by decide)).add (.const (c := 1) (by decide))).mono (by decide)).mul
        towerConstantsGt_7).instFactorialMax)

private theorem towerConstantsFactorial : TowerConstantsImpl id 13 factorialInProof_23 :=
  show TowerConstantsImpl id 13 fun g => factorialInProof g * factorialInProof_6 g from
    (towerConstantsFactorial_2.mono (by decide)).mul towerConstantsFactorial_3

theorem ackBoundAckMonoLeft : FactorialAckCondition_3 := fun g =>
  (towerConstantsFactorial.ackBound_20 (by decide) g).trans (ack_mono_left _ (by decide))

end Arithmetic.AbelianHeights
