module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition2

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2

open AbcStatement

namespace PrimePeriodPairCondition_6

theorem zModNePow (p : ℕ) [Fact p.Prime] :
    (Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} : ℝ) = (p : ℝ) ^ 2 - 1 := by
  have h1 : Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [h1, Nat.cast_sub h2]
  push_cast
  ring

theorem powBoundInProof_712 (p b d : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ b) (hd : 5 * b ≤ d) :
    p ^ 4 * (180 * b) ^ 2 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by
  have hsq : 25 * b ^ 2 ≤ d ^ 2 := by nlinarith
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hnum : 32400 * p ^ 4 ≤ 250000 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  have hc : 0 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  calc p ^ 4 * (180 * b) ^ 2 = 32400 * p ^ 4 * b ^ 2 := by ring
    _ ≤ 250000 * (p ^ 2 - 1) * p ^ 2 * b ^ 2 := by gcongr
    _ = 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * (25 * b ^ 2) := by ring
    _ ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by gcongr

end PrimePeriodPairCondition_6

theorem hcardHdisj : CorollariesCondition_196 := by
  intro hC hF hD p _ Λ J hp hΛ hJImpl
  obtain ⟨S, x, hcard, h0, haddImpl, hmul, hdisj, hdiag⟩ := hF p J (by omega) hJImpl
  refine hC p Λ (matrixZMod_20 J) _ S x (weierstrassPElimCexp Λ {zMod_55 p}) hΛ h0 haddImpl hmul hdisj
    (fun i => by rw [hdiag i]) ?_
  have hδ := hD p Λ hp hΛ
  rw [PrimePeriodPairCondition_6.zModNePow, hcard]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hb : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have key := PrimePeriodPairCondition_6.powBoundInProof_712 p _ ‖weierstrassPElimCexp Λ {zMod_55 p}‖ hp2 hb
    (by rw [← mul_div_assoc]; exact hδ)
  rw [mul_div_assoc]
  push_cast
  linarith

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2
