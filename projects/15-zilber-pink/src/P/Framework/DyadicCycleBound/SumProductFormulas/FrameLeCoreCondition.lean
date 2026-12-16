module

public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import P.Framework.DyadicCycleBound.SumProductFormulas.UniformMordellCountSharpEqRoot

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section


theorem frameLeCoreCondition {𝓛 : MatrixSubmoduleSrcData} {P : FrameFrameNormData} {k nR tNotMem G q₀ u x : ℕ} {linearIndependentInProof : Bool → ℕ}
    {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3}
    {f : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3} (h : LowOrbitRangeActionData P k P.σ nR tNotMem G q₀ u linearIndependentInProof E
      fun w : 𝓛.valuationSubringInProof × zMod 𝓛.T' → submoduleInProof_6 (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : linearIndependentInProof false ≤ card 𝓛.matrixSubmodule_2) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : tNotMem ≤ G * (𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.submoduleInProof_25 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h8Impl : x ≤ 2 ^ 𝓛.T) :
    ∃ PrImpl : GoodCardBoundSubmoduleSrcData 𝓛 x, ∀ L : (zMod 𝓛.T → 𝓛.valuationSubringInProof → F) → submoduleInProof_3, (∀ y, CoeffSupportCondition 0 P.i₀ (L y)) →
      ∑ y, idealEqLog P.frameInProof.D (L y) ≤ 2 ^ P.c →
      CoreCondition (2 * k / 2 ^ P.frameInProof.s) (comapBoundZeroLeOneLe P.frameInProof.H P.i₀ (∑ y, L y * f y))
        (comapBoundZeroLeOneLe P.frameInProof.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, adjoinEqTop (PrImpl.good κ) * (PrImpl.cardBound_3 κ).val E (𝓛.submoduleInProof_127 y))) := by
  obtain ⟨R, submoduleInProof_49, _, _, lab, V, hR, idealAbsNorm_16, hTn, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, hIsUnitEqBy⟩ := LocPosCondition.addLeCard hA.symm
  obtain ⟨a1, a2, a3, a4Impl⟩ := LocPosCondition.powBoundInProof_283 hA1 (by omega) (h7.trans h8Impl)
  have spanBoundSubmodule : card (zMod 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨padicIntDistinct, c0, c1⟩ := LocPosCondition.existsSubmoduleSubgroup (submoduleInProof_49 := submoduleInProof_49) (subgroupInProof := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨leCiSupBddAboveRangeLe, tg, hF, hc, hw⟩ := hS false _ _ _ (LocPosCondition.submoduleInProof_204 (LocPosCondition.valuationSubringSubalgebra_2 𝓛)) padicIntDistinct _ q _
    (LocPosCondition.submoduleEqZero_9 _) c0 h1 hIsUnitEqBy (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ zMod 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [spanBoundSubmodule]; omega)
  obtain ⟨cardBound_3, hok, hfnImpl⟩ := LocPosCondition.cardBoundEqElim
    (TwoFamGenSymData := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelReduction.ValuationCondition P.σ lab fun r => κ (e r))
    c0 c1 (hF.supportEqAlgebraMap fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (zMod 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [spanBoundSubmodule]; omega : card (zMod 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => cardBound_3 (Function.uncurry κ), fun κ hκ => (hok _ hκ).1,
    (hfnImpl.evalDistinctElim (submoduleInProof_4.algebIdentity e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [spanBoundSubmodule, pow_succ]; omega))).le
      ((LocPosCondition.powBoundInProof_314 (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.cardLeMul_7 (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert LocPosCondition.valuationConditionIdentity hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, adjoinEqTop]
  split_ifs with hκ
  · rw [(hok κ hκ).2]
  · simp

end
end ArithmeticProofFramework.DyadicCycleBound
