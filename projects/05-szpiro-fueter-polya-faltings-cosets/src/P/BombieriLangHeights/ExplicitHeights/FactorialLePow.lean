module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open Arithmetic.V.EffectiveForm

variable {G G' : ℕ → ℕ}

theorem powBoundInProof_727 (hG : ValuationCondition G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have hpowImpl : t ^ n ≤ G^[1] g := hG.derivIdealSheafIterate_pow_le (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.addBound_4 g
    rw [Function.iterate_one]
    omega
  have hNLeAdd : n + M ≤ G^[2] g :=
    hG.add_memInProof (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.mulLeMax htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.add_memInProof hNLeAdd h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.add_memInProof (hG.up hpowImpl (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.add_memInProof hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem factorialLePow_12 (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have liftInProof_38 : G (G (G^[8] g)) ≤ G^[10] g := hG.powBoundInProof_4 hA
  have hpowImpl : t ^ n ≤ G^[1] g := hG.derivIdealSheafIterate_pow_le (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans hpowImpl) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.factorialLeExp hA
  refine ⟨hL.le (hG.add_memInProof hc' hfac) (by norm_num), hL.le liftInProof_38 (by norm_num), hL.le hA (by norm_num),
    (hG.valuationStrictBound_2 _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.valuationStrictBound_2 _)⟩

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
