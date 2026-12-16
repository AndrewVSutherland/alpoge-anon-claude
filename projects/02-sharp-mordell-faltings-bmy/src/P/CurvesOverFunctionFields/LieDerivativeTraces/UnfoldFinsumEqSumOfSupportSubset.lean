import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace ZpowTwoZpowOneTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem finsuppAddApply (hC : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (P : PlaceImpl k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.oneLeFinrank (0 - 2 * X.K P) q := by
  have h := (hC.placeCondition k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end ZpowTwoZpowOneTheory

open ZpowTwoZpowOneTheory in
theorem unfoldFinsumEqSumOfSupportSubset : DerivationConditionCondition_4 := by
  intro hC xRepInProof_4 derivationInProof_138 k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.unfoldVAdd
  unfold flipCondition
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨haddImpl, -, -, -, hgeImpl, -, -, -, hK, hres⟩ := xRepInProof_4 k F X P (z P) hz
    have hparImpl := P.evalIdentity_6 hC.ratFunc_3
    have hdiff := ((derivationInProof_138 k F X d a hl).2 P (z P) hz).2.2.1 P.aevalIff_4 hparImpl
    have hq2Impl := finsuppAddApply hC X P hq
    have hprodImpl : P.oneLeFinrank (0 - 1 * X.K P) (q * (a P.aevalIff_4 / X.D P.aevalIff_4 - a (z P) / X.D (z P))) := by
      have := P.algebraMapInProof_3 hM hq2Impl hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 hprodImpl
    have hzeroImpl := (hgeImpl 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.aevalIff_4 / X.D P.aevalIff_4 / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.aevalIff_4 / X.D P.aevalIff_4 - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, haddImpl, hzeroImpl, add_zero]
  · intro P hP
    by_contra hdInProof
    apply hP
    have hparImpl := P.evalIdentity_6 hC.ratFunc_3
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := xRepInProof_4 k F X P P.aevalIff_4 hparImpl
    have hq2Impl := (hK 2 0 q).1 (finsuppAddApply hC X P hq)
    have h1 : P.oneLeFinrank 0 (q / X.D P.aevalIff_4 ^ (2 : ℤ) * a P.aevalIff_4) := by
      simpa using P.algebraMapInProof_3 hM hq2Impl (hp.2 P hdInProof)
    have h2 : P.oneLeFinrank (0 - 1 * X.K P) (q * a P.aevalIff_4 / X.D P.aevalIff_4) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.ratFunc_16 k F X P _ (by simpa using h2)

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
