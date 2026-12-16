import P.EffectiveAbelianVarieties.TowerConstants.AckCondition2
import P.EffectiveAbelianVarieties.TowerConstants.TowerConstants

namespace Arithmetic.AbelianHeights

open _root_.ExplicitAbelianVarieties

private theorem towerConstantsGt_4 :
    TowerConstantsImpl (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => factorialInProof_66 p.1 p.2 := by
  have hx : TowerConstantsImpl (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .algebraMapIdentity .fst fun _ => le_self_add
  have hy : TowerConstantsImpl (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .algebraMapIdentity .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have prodEqMul := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul prodEqMul
  have elimMono := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul elimMono
  have n := (hy.mono (by decide)).mul b
  have tg := (TowerConstantsImpl.const (c := 2) (by decide)).mul hx
  have hMonoIdentity_56 := (hy.mono (by decide)).pow tg
  have n2Impl := n.pow (.const (c := 2) (by decide))
  have d := (TowerConstantsImpl.const (c := 2) (by decide)).mul n2Impl
  have e := (TowerConstantsImpl.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := elimMono.pow (hMonoIdentity_56.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem ackCondition_5 : AckCondition_11 := fun g M =>
  (towerConstantsGt_4.ackBound_20 (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end Arithmetic.AbelianHeights
