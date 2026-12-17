import P.AbcPolynomialMethod.ArtinHasseExponentials.DepMax
import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry MixedDepthWittComparison MixedDepthWittComparison.DepFrobeniusTheory

open E.ConstantFamily in
theorem cardBoundCount : DepConstantFamilyCondition :=
  have cardBound_2 : DepElimInrCondition := evalBoundDep_3 unfoldAddMul
  have count : DepGeneralPositionCondition := cardBoundDep cardBound_2
  have total : DepDepConditionCondition_4 := depCount_2 (evalBoundDep unfoldAddMul)
  have existsAlgebraicIndepOnInjective : DepMaxCondition_2 := totDep total (depCount (evalBoundDep_2 unfoldAddMul))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := depMax_2
  depHmarked h₃ (hzeroDep (depHcont_2 h₁ h₂ h₃ h₄ depRep depHcont depValuationIdentity depElimInr)
    depKey depWeight depMemFilter
    (h₆ depGeneralPosition (h₅ existsAlgebraicIndepOnInjective cardBound_2 count) (depWide existsAlgebraicIndepOnInjective cardBound_2 count) (depSubmodule_3 existsAlgebraicIndepOnInjective total count) existsAlgebraicIndepOnInjective total))

theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeInProof : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : UltrafilterTendstoAtTopRepData, s.A ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
      (y : V → ι → WittVectorSubfieldCarrier p), ModFibreTransportBotData ζ ξ (σ ^ 2) l → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition (Matrix.of w) → E.ConstantFamily.comparisonConstant (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * relDep_2 ξ Z w σ s ∧ ∀ x x' : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) → x'.ForAllDataInProof (IhCases.SubringLamCondition k) →
        subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ k →
        |RealValuedLattice.rel (subInProof_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subInProof_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmoduleSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s := by
  have hnum : E.ConstantFamily.ComparisonConstantMaxCondition := E.ConstantFamily.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamily.maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeInProof
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WittCoordinatePolynomials.elimInr dep) := by
    obtain ⟨l⟩ := hNeInProof
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.subgroupEquivEval dep := Fintype.card_pos
  have hbkImpl : E.ConstantFamily.subgroupEquivEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittCoordinatePolynomials.elimInr dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.subgroupEquivEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordImpl : ∀ β : WittCoordinatePolynomials.elimInr dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialInProof_120⟩ := E.ConstantFamily.maxNonneg.2 (E.ConstantFamily.subgroupEquivEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFInProof_2, hIntermediateFieldIdentity_2⟩ := hnum (E.ConstantFamily.subgroupEquivEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvImpl, par⟩ := E.ConstantFamily.cardMulNonneg (WittCoordinatePolynomials.elimInr dep) (fIff dep) n
    (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) hε0 hDep_5 hn1 hordImpl
  have core := cardBoundCount dep n k hNeInProof hDepPos_3 hk (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) hε0 hSubMemPow hDep_5 polynomialInProof_120
    (E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    (E.ConstantFamily.maxSqrt_2 (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    (E.ConstantFamily.maxMaxSqrt_2 (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k)) hA hvImpl par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.subgroupEquivEval dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamily.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkImpl hn le_rfl
  refine ⟨⟨E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k), E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstant (a ^ 2) a k : ℝ) *
      (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModIdentity_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldIdentity_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModIdentity_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.subgroupEquivEval dep) n k *
          (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.subgroupEquivEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.subgroupEquivEval dep) k) / 2) := hFInProof_2
      _ ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.KeepKeepData
