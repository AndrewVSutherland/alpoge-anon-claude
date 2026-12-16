module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrixIdentity_150 : intMatrixCast ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (intMatrixCast ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem fromColsIdentity_4 : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem evalDistinctEqComapSubmodule (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    rationalImage (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)) =
            Γ ⊓ S.comap (intMatrixCast ℚ r) ∧
      restrictedKernel (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)) = ⊥ := by
  simp only [rationalImage, restrictedKernel, directSumSubspace, fromColsIdentity_4, matrixIdentity_150]
  refine ⟨SubmoduleSystem.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction,
      SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-arithmeticAction _ (intMatrixCast ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3,
      Submodule.mem_bot, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem evalDistinctEqTop_2
    (h : FiniteMassSubmoduleSystem.rank Γ + FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank (Γ ⊓ S.comap (intMatrixCast ℚ r)) + Fintype.card κ) :
    rationalImage (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := evalDistinctEqComapSubmodule r Γ S
  have e₁ : FiniteMassSubmoduleSystem.rank (directSumSubspace Γ S) = FiniteMassSubmoduleSystem.rank (rationalImage (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)) +
      FiniteMassSubmoduleSystem.rank (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S)) := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker _ _
  have e₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (restrictedKernel (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S))
  rw [show SubmoduleSystem.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, FiniteMassSubmoduleSystem.rank_bot, add_zero] at e₂
  refine FiniteMassSubmoduleSystem.aEqB_4 le_top ?_
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one]
  linarith [FiniteMassSubmoduleSystem.rank_directSum Γ S]
theorem logLeComapSubmodule_2 (ν : CharZeroInjectiveCondition A) (hΓ : A.IsStepGenerated Γ) (hS : A.IsStepGenerated S)
    (top : rationalImage (fromCols r (1 : Matrix κ κ ℤ)) (directSumSubspace Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.degSupp ν Γ + d.degSupp ν S + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (directSumSubspace Γ S) +
        FiniteMassSubmoduleSystem.rank S * Real.log q - d.rationalMapDegreeDefect (directSumSubspace Γ S) (fromCols (intMatrixCast ℚ r) (q • 1)) -
        lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ d.degSupp ν (Γ ⊓ S.comap (intMatrixCast ℚ r)) := by
  have hX := submoduleSystemDirectSumSubmodules hΓ hS
  have hK := subSubmoduleSystem (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := evalDistinctEqComapSubmodule r Γ S
  have a := d.evalDistinctLeIntegralIdentity ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.evalDistinctLeIntegralIdentity ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.integralIdentityIdentity_4 hX, matrixIdentity_150, top, d.subEqZero_11, d.addIdentity_140 ν hΓ hS] at a
  rw [← d.integralIdentityIdentity_4 hK, fromColsIdentity_4, h₁, h₂, d.subEqZero_9, Finset.sum_empty] at b
  have c := d.matrixIdentity_171 hΓ hS (intMatrixCast ℚ r) 1 hq.ne'
  have e := d.matrixLeCard (submoduleSystemInf hX (comapSubmoduleSub (fromCols (intMatrixCast ℚ r) (q • 1)) subInProof_21))
  rw [SubmoduleSystem.Sub.matrixEqS, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [restrictedKernel, matrixIdentity_150] at a b
  linarith
end FromColsSubTheory
end ArithmeticProofFramework
