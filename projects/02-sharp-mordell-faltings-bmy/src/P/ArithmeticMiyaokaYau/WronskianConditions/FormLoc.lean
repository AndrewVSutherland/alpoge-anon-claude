import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem formLoc : GenConditionCondition := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have grImpl := T.evalEqPow.form.redInProof L Ω F t₀ hB X b S M hM β 1
  have matrixVandermondeEq := T.loc.localInProof_2 L Ω F t₀ hB X b
  have mvPolynomialEqEval_2 : ∀ i a, M.mvPolynomialEqEval_2 X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [EtaleCoordinates.mvPolynomialEqEval_2, zpow_one]
    exact (matrixVandermondeEq.1 _ _ (matrixVandermondeEq.2 S M.toValuationRedRedData hM.toValuationAlgebraMapInjRedData i).1).2 a
  simp only [zpow_one] at grImpl
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (grImpl _).1]; exact (mvPolynomialEqEval_2 _ a).trans h.2.1,
      by rw [mul_comm, (grImpl _).2.1]; exact (mvPolynomialEqEval_2 _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, c3Impl, -⟩ := T.evalEqPow.heightInProof_7 Ω F X x _ (x.evalIdentity_6 hC.ratFunc_3)
    have := (c3Impl 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.algebraMapInProof_3 hC.unfoldVAdd (.inr ((T.loc.rangeEqTop L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, hvImpl, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.rangeBound, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.integerInProof_3 L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, EtaleCoordinates.gen, if_pos h] at this
    rw [EtaleCoordinates.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.topMemRangeBound.mpr hn)
  rw [(T.loc.parInProof L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v hvImpl) hvImpl, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end Arithmetic.Parshin.Loc
