module

public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

private lemma aevalEqAlgebraMap_43 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (prodInProof_2 L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [prodInProof_2, map_list_prod, Function.comp_def]

theorem hconstNil : AevalConditionCondition_7 := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [prodInProof_2, evalInProof_5] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (prodInProof_2 (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (prodInProof_2 L) +
          G.eval b • (aeval x (prodInProof_2 (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, aevalEqAlgebraMap_43, aevalEqAlgebraMap_43,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have honeImpl := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      aevalEqAlgebraMap_43, honeImpl]
    cases L with
    | nil => simp [evalInProof_5]
    | cons c L => simp [evalInProof_5]

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
