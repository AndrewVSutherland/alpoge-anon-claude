import P.AbcPolynomialMethod.TowerConstants.DegreeBelow

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms Arithmetic.E.LamIdentityAbcStatementCondition

namespace MonicConditionBelowCondition

theorem monicConditionLeMaxCandidateOrder (q t : ℕ) :
    MonicCondition.arithmeticMonicCondition q ≤ monicCondition_2 q t ∧ maxCandidateOrder q t ≤ monicCondition_2 q t ∧ 20 ≤ monicCondition_2 q t := by
  have hs : MonicCondition.arithmeticMonicCondition q = 7 * q + 40 := by
    simp only [MonicCondition.arithmeticMonicCondition, MonicCondition.arithmeticMonicCondition_3, MonicCondition.arithmeticMonicCondition_2, MonicCondition.arithmeticMonicCondition_4]; ring
  have hl : monicCondition_2 q t = 6 * (t + 1) * (q + 1) * (MonicCondition.arithmeticMonicCondition q + 1) := rfl
  rw [hl, maxCandidateOrder, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end MonicConditionBelowCondition

theorem cardMaxCandidateOrder_2 : MonicConditionBelowCondition := by
  intro d q t _ hm hκ
  obtain ⟨hslImpl, hrlImpl, hLogEqLogNonneg_6⟩ := MonicConditionBelowCondition.monicConditionLeMaxCandidateOrder q t
  have e : arithmeticAllDegreesForm_5 d q t = cardInProof d q (maxCandidateOrder q t) (MonicCondition.arithmeticMonicCondition q) (monicCondition_2 q t) (monicConditionMonicCondition q t)
      (monicConditionFactorial q t) := rfl
  have eyImpl : monicCondition d q t = d + q + monicCondition_2 q t := rfl
  rw [e]
  generalize monicCondition d q t = y at hm hκ eyImpl ⊢
  generalize monicConditionFactorial q t = κ at hκ ⊢
  generalize monicConditionMonicCondition q t = m at hm ⊢
  generalize monicCondition_2 q t = l at hslImpl hrlImpl hLogEqLogNonneg_6 eyImpl ⊢
  generalize maxCandidateOrder q t = r at hrlImpl ⊢
  generalize MonicCondition.arithmeticMonicCondition q = s at hslImpl ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @belowBelow 0 y hy
  have n := @belowBelow 1 y hy
  have Y : BelowInProof 0 y 0 y := belowInProof Nat.lt_two_pow_self.le
  have L : BelowInProof 0 y 0 l := Y.lamInProof_2 (by omega)
  have D : BelowInProof 0 y 0 d := Y.lamInProof_2 (by omega)
  have Q : BelowInProof 0 y 0 q := Y.lamInProof_2 (by omega)
  have S : BelowInProof 0 y 0 s := Y.lamInProof_2 (by omega)
  have R : BelowInProof 0 y 0 r := Y.lamInProof_2 (by omega)
  have M : BelowInProof 0 y 6 m := belowInProof (by omega)
  have M1Impl := M.add (n₀ 1)
  have T := (n₀ 8).mul (M1Impl.pow 2)
  have K' := ((n₀ 4).mul Q).mul M1Impl
  have C := M1Impl.mul (((n₀ 2).mul T).mul (L.add S))
  have G : BelowInProof 0 y 14 (submoduleInProof_77 s l m) :=
    ((T.mul L).lamInProof_2 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : BelowInProof 0 y 16 (submoduleMaxBeta q s l m) := (K'.mul G).mono (by decide)
  have E : BelowInProof 1 y 42 (submoduleMaxBeta q s l m + κ + 1) := by
    have E' : BelowInProof 1 y 42 (submoduleMaxBeta q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : BelowInProof 1 y 44 (submoduleMaxBeta_3 d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).belowMax (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : BelowInProof 0 y 22 (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
