module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem matrixIdentity_951 [DecidableEq D] (q : ℤ) :
    idealMemAdjoin ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [idealMemAdjoin, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem padicValIntIdentity_5 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : subInProof_36 T ω (q : O) S = T.scale (padicValInt P q) S := by
  classical
  unfold subInProof_36 subInProof_33
  rw [matrixIdentity_951 ω q]
  exact hT S hS q hq

theorem sIdentity_48 (S : T.Sub (κ × D)) : subInProof_36 T ω (1 : O) S = S := by
  classical
  unfold subInProof_36 subInProof_33
  have h := matrixIdentity_951 (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact SubmoduleSystem.Sub.matrixEqS S

end ZeroFreeHalfPlane.Field
