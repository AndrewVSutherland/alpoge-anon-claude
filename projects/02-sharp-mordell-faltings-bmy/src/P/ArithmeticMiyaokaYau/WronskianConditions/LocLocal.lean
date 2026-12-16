import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem locLocal : GenConditionCondition_7 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have matrixVandermondeEq := T.loc.localInProof_2 L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, primrecGtUnpair⟩ := (T.evalEqPow.form.redInProof L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := primrecGtUnpair (by
    rw [EtaleCoordinates.mvPolynomialEqEval_2, zpow_one]
    exact ((matrixVandermondeEq.1 _ _ (matrixVandermondeEq.2 S M.toValuationRedRedData hM.toValuationAlgebraMapInjRedData _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.localRedCondition L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨g0Impl, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).valueNeZero_19 hC.ratFunc hC.frameCondition hC.derivationCondition β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 g0Impl) u0, ?_⟩
    rw [hC.unfoldVAdd _ _ _ _ _ (mul_ne_zero d0 g0Impl) u0, hC.unfoldVAdd _ _ _ _ _ d0 g0Impl, u1, g1, hC.ratFunc_9 _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, c3Impl, -⟩ := T.evalEqPow.heightInProof_7 L _ (S.X β.1) β.2 _ (β.2.evalIdentity_6 hC.ratFunc_3)
    have := (c3Impl 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.leTransInProof (by omega) (β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.algebraMapInProof_3 hC.unfoldVAdd this (.inr g1.ge)) (.inr u1.ge))

end Arithmetic.Parshin.Loc
