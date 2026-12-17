import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.RankDimensionComparison.ComputablePrimrec
import P.AbcPolynomialMethod.RankDimensionComparison.OneLeMulOfOneLeOfOneLe
import P.AbcPolynomialMethod.RankDimensionComparison.CardMulNonneg

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm

theorem depConstantFamily : ConstantFamilyComparisonConstant := by
  intro polynomialPadicAlgCl_2 ι _ _ dep n k hNeInProof hDepPos_3 hι hn
  have hnum : E.ConstantFamily.ComparisonConstantMaxCondition := E.ConstantFamily.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamily.maxNonneg
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeInProof) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeInProof
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WittCoordinatePolynomials.elimInr dep) := by
    obtain ⟨l⟩ := hNeInProof
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.subgroupEquivEval dep := Fintype.card_pos
  have hbkImpl : E.ConstantFamily.subgroupEquivEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittCoordinatePolynomials.elimInr dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.subgroupEquivEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordImpl : ∀ β : WittCoordinatePolynomials.elimInr dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialInProof_120⟩ := E.ConstantFamily.maxNonneg.2 (E.ConstantFamily.subgroupEquivEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFInProof_2, hIntermediateFieldIdentity_2⟩ := hnum (E.ConstantFamily.subgroupEquivEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvImpl, par⟩ := E.ConstantFamily.cardMulNonneg (WittCoordinatePolynomials.elimInr dep) (fIff dep) n
    (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) hε0 hDep_5 hn1 hordImpl
  have core := polynomialPadicAlgCl_2 dep n k hNeInProof hDepPos_3 hk (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) hε0 hSubMemPow hDep_5 polynomialInProof_120
    (E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    (E.ConstantFamily.maxSqrt_2 (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    (E.ConstantFamily.maxMaxSqrt_2 (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k)) hA hvImpl par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.subgroupEquivEval dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstantDiagonal k := by
    exact_mod_cast E.ConstantFamily.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkImpl hn le_rfl
  refine ⟨⟨E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k), E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstantDiagonal k : ℝ) *
      (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModIdentity_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldIdentity_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModIdentity_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.subgroupEquivEval dep) n k *
          (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) / 2) := hFInProof_2
      _ ≤ E.ConstantFamily.comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
