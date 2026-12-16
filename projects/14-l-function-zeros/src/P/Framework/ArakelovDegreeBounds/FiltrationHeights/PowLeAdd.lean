module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def evalDistinctElim {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem oneApplyEq (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : intMatrixCast R (evalDistinctElim t) = evalDistinctElim (intMatrixCast R t) := by
  ext k (i | k')
  · simp [evalDistinctElim]
  · by_cases h : k = k' <;> simp [evalDistinctElim, h]

section Graph
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev evalDistinctEqComapSubmodule : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).directSum Λ ⊓ comap (evalDistinctElim t) ⊥

omit [DecidableEq ι] in
theorem comapSubmoduleIffInr {x : ι ⊕ κ → M.W} : x ∈ (evalDistinctEqComapSubmodule t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subEqTop_6, Submodule.mem_top,
    true_and, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, evalDistinctElim, arithmeticActionIdentity_6, arithmeticActionIdentity_11,
    arithmeticActionEqEval, add_neg_eq_zero]

theorem fromColsEqComapSubmodule : (evalDistinctEqComapSubmodule t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap t := by
  refine SubmoduleSystem.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (comapSubmoduleIffInr t Λ).1 hx
    rwa [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero, h₂]
  · refine ⟨Sum.elim y (arithmeticAction M.W t y), (comapSubmoduleIffInr t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]; rfl

theorem comapSubmoduleEqBot_8 : evalDistinctEqComapSubmodule t Λ ⊓ comap (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6] using hp
  have hx := h0 ▸ (comapSubmoduleIffInr t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem selIdentityLeRfl : FiniteMassSubmoduleSystem.rank (evalDistinctEqComapSubmodule t Λ) = FiniteMassSubmoduleSystem.rank (M := M) (Λ.comap t) := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), fromColsEqComapSubmodule, comapSubmoduleEqBot_8, FiniteMassSubmoduleSystem.rank_bot,
    add_zero]

omit [DecidableEq ι] in
theorem subEqTop_14 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).directSum Λ).map (evalDistinctElim t) = ⊤ := by
  rw [evalDistinctElim, SubmoduleSystem.Sub.directSumSubmodulesIdentity, h, top_sup_eq]
end Graph

variable {A : ArithmeticGaussianGeometry} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem topEqMatrix_4 (Λ : A.M.Sub κ) : restrictedKernel (evalDistinctElim t) (directSumSubspace ⊤ Λ) = evalDistinctEqComapSubmodule (intMatrixCast ℚ t) Λ := by
  rw [ArithmeticGaussianGeometry.restrictedKernel, oneApplyEq]

theorem resRed_4 (d : ArakelovDegree A) (hΛ : A.IsStepGenerated Λ) (P : Nat.Primes) :
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P Λ).comap (intMatrixCast _ t)) - FiniteMassSubmoduleSystem.rank (M := A.M) (Λ.comap (intMatrixCast ℚ t)) ≤
      A.localImageDefect P (evalDistinctElim t) (directSumSubspace ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := directSumSubspace ⊤ Λ with hS
  have hQ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (evalDistinctElim t)) S
  rw [show S ⊓ comap (intMatrixCast ℚ (evalDistinctElim t)) ⊥ = restrictedKernel (evalDistinctElim t) S from rfl, hS, topEqMatrix_4, selIdentityLeRfl, ← hS] at hQ
  have hred : A.red P S = (⊤ : (A.res P).M.Sub ι).directSum (A.red P Λ) := by
    rw [hS, directSumSubspace, A.red_directSum, ArithmeticGaussianGeometry.redEqTop]
  have hK := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast _ (evalDistinctElim t)) (A.red P S)
  rw [oneApplyEq, hred, selIdentityLeRfl, ← hred, ← oneApplyEq, A.rank_red] at hK
  have hr := ENNReal.toReal_mono (ArithmeticGaussianGeometry.matrixDistinct P
    (d.summable _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules ArithmeticGaussianGeometry.subInProof_24 hΛ))) (A.map_red_le_and_rel_le P (evalDistinctElim t) S).2
  rw [FiniteMassSubmoduleSystem.relEqSub (A.map_red_le_and_rel_le P (evalDistinctElim t) S).1, A.rank_red] at hr
  rw [ArithmeticGaussianGeometry.toRealIdentity]; linarith

variable (d : ArakelovDegree A) (ν : CharZeroInjectiveCondition A)

theorem topLeComapSubmodule (hΛ : A.IsStepGenerated Λ) : d.degSupp ν (restrictedKernel (evalDistinctElim t) (directSumSubspace ⊤ Λ)) ≤
    d.degSupp ν (Λ.comap (intMatrixCast ℚ t) : A.M.Sub ι) + lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  have hG := ArithmeticGaussianGeometry.subSubmoduleSystem (evalDistinctElim t) (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules ArithmeticGaussianGeometry.subInProof_24 hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : intMatrixCast ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.evalDistinctLeIntegralIdentity ν p hG ∅ (Finset.disjoint_empty_left _)
  have hvImpl := d.matrixLeCard hG
  rw [← d.integralIdentityIdentity_4 hG, hp] at h
  rw [topEqMatrix_4] at h hvImpl ⊢
  rw [ArithmeticGaussianGeometry.restrictedKernel, ArithmeticGaussianGeometry.rationalImage, hp, comapSubmoduleEqBot_8, fromColsEqComapSubmodule, d.subEqZero_9] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def powLeAdd (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * lamBinEntropy (m + 2 * n)

theorem evalDistinctLeComapSubmodule (hΛ : A.IsStepGenerated Λ) {N : ℝ} (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degSupp ν Λ - d.degSupp ν (rationalImage (evalDistinctElim t) (directSumSubspace ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (evalDistinctElim t) (directSumSubspace ⊤ Λ) -
      powLeAdd (Fintype.card ι) (Fintype.card κ) N ≤ d.degSupp ν (Λ.comap (intMatrixCast ℚ t) : A.M.Sub ι) := by
  have hS := ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (ArithmeticGaussianGeometry.subInProof_24 (ι := ι)) hΛ
  have h := d.evalDistinctLeIntegralIdentity ν (evalDistinctElim t) hS s hs
  have hk := topLeComapSubmodule t d ν hΛ
  have hn : StepLogCondition_2 (intMatrixCast ℚ (evalDistinctElim t)) N := by
    rw [oneApplyEq]; rintro k (i | k')
    · simpa [evalDistinctElim] using ht k i
    · by_cases e : k = k' <;> simp [evalDistinctElim, e, hN, zero_le_one.trans hN]
  have hvImpl := d.logCardLe hS (by linarith) hn
  rw [d.integralIdentityIdentity_4 hS, Fintype.card_sum, add_assoc, ← two_mul] at hvImpl
  have hl := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (M := A.M) (le_top : (directSumSubspace ⊤ Λ).map (intMatrixCast ℚ (evalDistinctElim t)) ≤ ⊤)
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) :=
    monotoneInProof_4 (by omega)
  rw [d.addIdentity_140 ν ArithmeticGaussianGeometry.subInProof_24 hΛ, d.subEqZero_11, zero_add] at h
  unfold powLeAdd
  linarith

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
