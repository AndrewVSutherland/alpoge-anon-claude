module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ExistsIdealMvPolynomial
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow2
public import P.BinaryFormInterpolation.RationalMapPullbacks.EIdentity

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory

open ArithmeticProofFramework

namespace DetOfLowerTriangularToDualLtToDualTheory

section SubgroupCoreConditionCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSpanMonoLe {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership U e ≤ BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership U' e := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  simp only [BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership] at hx ⊢
  rw [BinaryForms.iffEquivIdentity] at hx ⊢
  exact fun j => SubmoduleSystem.Sub.iffIffConst.mp (hU j) (hx j)

theorem supportMonomialBound_3 (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial g U e ≤ BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial g U' e :=
  SubmoduleSystem.Sub.monoIdentity _ (submoduleSpanMonoLe hU e)

theorem supportMonomialEqTop {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro x _
    simp only [BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership]
    rw [BinaryForms.iffEquivIdentity]
    intro j
    rw [SubmoduleSystem.Sub.subEqTop_6]
    exact Submodule.mem_top
  show (BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership _ e).map (BinaryForms.symPowMatrix g e) = ⊤
  rw [hf, BinaryForms.SubSatTheory.matrixEqComapSubmodule hg, SubmoduleSystem.Sub.subEqTop_2]

theorem supportMonomialEqBot_2 {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership U q = ⊥ := by
  apply le_bot_iff.mp
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  simp only [BinaryForms.DetFinTwoValSuccTheory.maximalIdealMembership] at hx
  rw [BinaryForms.iffEquivIdentity] at hx
  rw [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at this
  exact congrFun this ()

theorem subLeSupportMonomial_3 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (BinaryForms.polyMulMatrix (BinaryForms.rowPolynomial g 0 ^ m * Q) e e'') ≤ BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial g U e'' := by
  rw [← BinaryForms.ComapEqTruncTheory.eIdentity_2 (BinaryForms.rowPolynomial g 0 ^ m) hQ e'', ← SubmoduleSystem.Sub.hIdentity]
  refine (SubmoduleSystem.Sub.monoIdentity _ le_top).trans ?_
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, ZeroFreeHalfPlane.subEqE hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, supportMonomialEqTop hg]

theorem xEqZero_29 {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : arithmeticAction M.W B x = 0) : x = 0 := by
  have hdetImpl : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = arithmeticAction M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B hdetImpl, arithmeticActionEqEval]
    _ = 0 := by rw [arithmeticActionIdentity, hx, map_zero]

theorem xEqZero_41 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, arithmeticAction M.W (BinaryForms.matrixInProof_66 (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, hkerImpl⟩ := BinaryForms.matrixInProof_160 (M := M) g hg matrixInProof_15 (fun _ => q) 0
  have hJImpl : arithmeticAction M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      BinaryForms.matrixInProof_66 (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [arithmeticActionEqSum, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ hkerImpl (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mpr (by rw [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]; exact hJImpl))
  rw [SubmoduleSystem.Sub.specIffTop] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [arithmeticActionEqSum]

end SubgroupCoreConditionCondition

end DetOfLowerTriangularToDualLtToDualTheory

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory
