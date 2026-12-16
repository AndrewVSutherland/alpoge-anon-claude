module
public import P.Framework.PointHyperplaneModels.SL2Representations.StabOff

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem supLeCard {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, FiniteMassSubmoduleSystem.rank (A j) ≤ c) : FiniteMassSubmoduleSystem.rank (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [FiniteMassSubmoduleSystem.addBound_38 (A j) (s.sup A), h j]

namespace SubalgebraEndUZeroStabData
variable (S : SubalgebraEndUZeroStabData M) (N : ℕ)

def computableGtTail : M.Sub Unit := ⨆ i, ((S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N).subInProof_3 (S.u 1)).subInProof_3 (S.π i)

theorem iciIdentity_6 : S.computableGtTail N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, integrableGtNorm (S.U m * S.π l) := by
  rw [computableGtTail, S.toSubalgebraEndIdemSupportIdentityData_2.iciIdentity_3, S.signInl.mulIdentity_303]

theorem iioIdentity_5 : S.computableGtTail N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, integrableGtNorm (S.V m * S.π l) := by
  rw [computableGtTail, S.join, S.toSubalgebraEndIdemSupportIdentityData_2.iioIdentity_2, S.signInr.mulIdentity_303]

theorem iciIdentityIioIdentity [Infinite K] : S.DerivationIntermediateFieldCondition (S.computableGtTail N) := by
  have hU := S.signInl.stabMemMul (Set.Ici (N : ℤ))
  have hV := (S.signInr.stabMemMul (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.iciIdentity_6 N ▸ hU.1 i, fun l => ⟨S.iciIdentity_6 N ▸ hU.2 l, S.iioIdentity_5 N ▸ hV l⟩⟩

theorem iciIdentityISupLe : S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N ≤ S.computableGtTail N := by
  rw [iciIdentity_6]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem iioIdentityISupLe : S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N) ≤ S.computableGtTail N := by
  rw [iioIdentity_5]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.valueEqZero_93, one_mul]

theorem joinEq (i : ℤ) : FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-i)) = FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i) := by
  rw [← appIdentitySubalgebraEnd (S.signInr.mvPolynomialIdentity 1), ← appIdentitySubalgebraEnd (S.signInl.mvPolynomialIdentity 1) (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i)]
  exact congrArg FiniteMassSubmoduleSystem.rank (S.join i).symm

theorem addBound_295 : FiniteMassSubmoduleSystem.rank (S.computableGtTail N) ≤ (2 * N + 2) * FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N) := by
  set P := (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N).subInProof_3 (S.u 1)
  have hP : ∀ i, FiniteMassSubmoduleSystem.rank (P.subInProof_3 (S.π i)) ≤ FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N) := fun i =>
    (FiniteMassSubmoduleSystem.valueNonneg_51 _ _).trans (FiniteMassSubmoduleSystem.valueNonneg_51 _ _)
  have le : S.computableGtTail N ≤ S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N ⊔ S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.subInProof_3 (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((submoduleSystemSubLe _ _).trans (S.toSubalgebraEndIdemSupportIdentityData_2.leISupOfLeLe h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((submoduleSystemSubLe _ _).trans (S.toSubalgebraEndIdemSupportIdentityData_2.leISupOfLeLe_2 h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.subInProof_3 (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc FiniteMassSubmoduleSystem.rank (S.computableGtTail N) ≤ _ := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le
    _ ≤ FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N) + FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-N)) +
        (Finset.Ico (-N : ℤ) N).card * FiniteMassSubmoduleSystem.rank (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N) :=
      (FiniteMassSubmoduleSystem.addBound_38 _ _).trans (add_le_add (FiniteMassSubmoduleSystem.addBound_38 _ _) (supLeCard _ _ hP))
    _ = _ := by rw [card, S.joinEq]; ring

theorem existsEventuallyGeAtTopAnd {ε : ℝ} (hε : 0 < ε) : ∃ N, FiniteMassSubmoduleSystem.rank (S.computableGtTail N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.toSubalgebraEndIdemSupportIdentityData_2.tendstoGtAtTop_44.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.addBound_295 N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (FiniteMassSubmoduleSystem.valueNonneg_5 (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank N))]
end SubalgebraEndUZeroStabData
end ArithmeticProofFramework.ResidueGeometry
