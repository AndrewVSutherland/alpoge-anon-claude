module

public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.OfBlowupDataOfSeq

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open IsWeightedHomogeneousLogHeightTheory Arithmetic.V.valuationInProof

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hidImpl : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le hidImpl 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem systemHomogeneous : LiftCondition_27 := by
  intro comapBound G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard finsuppSingle_53 F _ _ x v h0 hdetImpl hSpanGtWithLp htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (finsuppSingle_53 i).1 }
  have hS : S.NumberFieldFinrankCondition_5 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    comapBound S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard finsuppSingle_53
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (leAddRightLeSelfPowLe hG n)
    (fun d => by exact_mod_cast leAddRightLeSelfPowLe hG (n + d)) F x v ⟨h0, hdetImpl, hSpanGtWithLp, htan⟩

end Arithmetic.V.EffectiveForm.HeightBounds
