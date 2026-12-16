module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

section htsInProof_4
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem reprEqMatrix (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, matrixInProof_214 b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem reprIdentity_15 (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem matrixEqOne_58 : matrixInProof_214 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [matrixInProof_214, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem matrixIdentity_766 (σ τ : L ≃ₐ[ℚ] L) : matrixInProof_214 b (σ * τ) = matrixInProof_214 b σ * matrixInProof_214 b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact reprEqMatrix b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem matrixEqOne_55 : (1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [matrixEqOne_58, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem matrixIdentity_718 (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b τ) := by
  rw [matrixIdentity_766, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem matrixEqOne_72 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ⁻¹) = 1 := by
  rw [← matrixIdentity_718, mul_inv_cancel, matrixEqOne_55]

theorem matrixEqOne_71 (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) = 1 := by
  rw [← matrixIdentity_718, inv_mul_cancel, matrixEqOne_55]

omit [DecidableEq D] in
theorem matrixIdentity_632 (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ matrixInProof_214 b σ) * idealMemAdjoin b t = idealMemAdjoin b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [idealMemAdjoin, Matrix.map_apply]
  rw [← reprEqMatrix, map_mul, reprIdentity_15]
  rfl

omit [Fintype κ] in
theorem matrixIdentity_629 (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end htsInProof_4

section IntermediateFieldAlgebraicClosure
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrixEqComapSubmodule_5 {M : SubmoduleSystem.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) = X.comap ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ⁻¹) :=
  SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_72 b σ) (matrixEqOne_71 b σ) X

theorem matrixIdentity_559 {M : FiniteMassSubmoduleSystem.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ)) = FiniteMassSubmoduleSystem.rank X := by
  have h0 : (⊥ : M.Sub (κ × D)).comap ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) = ⊥ := by
    rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_71 b σ) (matrixEqOne_72 b σ), SubmoduleSystem.Sub.subEqBot_2]
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) X, h0, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

end IntermediateFieldAlgebraicClosure

theorem NumberFieldBasisFinrankActData.evalIdentityIdentity_17 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : evalIdentity_4.W.M.Sub κ) :
    ∃ S', evalIdentity_4.e κ S' = (evalIdentity_4.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) := by
  refine evalIdentity_4.hSIdentity _ ?_
  intro a
  calc ((evalIdentity_4.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ)).map (idealMemAdjoin b (a • (1 : Matrix κ κ L)))
      = ((evalIdentity_4.e κ S).map (idealMemAdjoin b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) := by
        rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, matrixIdentity_632, matrixIdentity_629]
    _ ≤ (evalIdentity_4.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ) := SubmoduleSystem.Sub.monoIdentity _ (evalIdentity_4.matrixBound_17 S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem overSpecEqS (S : h.W.M.Sub κ) : h.overSpec 1 κ S = S :=
  h.e_inj κ (by rw [h.subInProof_71, matrixEqOne_55, SubmoduleSystem.Sub.matrixEqS])

theorem overSpecIdentity_3 (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.overSpec (σ * τ) κ S = h.overSpec σ κ (h.overSpec τ κ S) :=
  h.e_inj κ (by simp only [h.subInProof_71, matrixIdentity_718, SubmoduleSystem.Sub.hIdentity])

theorem overSpecIdentity_4 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.overSpec σ κ (S ⊔ S') = h.overSpec σ κ S ⊔ h.overSpec σ κ S' :=
  h.e_inj κ (by simp only [h.subInProof_71, map_sup, SubmoduleSystem.Sub.subDirectSumSubmodules])

theorem overSpecIdentity_2 (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.overSpec σ κ (S ⊓ S') = h.overSpec σ κ S ⊓ h.overSpec σ κ S' :=
  h.e_inj κ (by simp only [h.subInProof_71, map_inf, matrixEqComapSubmodule_5, SubmoduleSystem.Sub.comapSubmoduleIdentity_3])

theorem overSpecBound (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.overSpec σ κ S ≤ h.overSpec σ κ S' := by
  have hsup := h.overSpecIdentity_4 σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem overSpecIdentity (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : FiniteMassSubmoduleSystem.rank (h.overSpec σ κ S) = FiniteMassSubmoduleSystem.rank S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.hCardIdentity, ← h.hCardIdentity, h.subInProof_71, matrixIdentity_559]

theorem overSpecEqAct (σ : L ≃ₐ[ℚ] L) (g : renamingGroup MixedAlphabetIndex) (S : h.W.M.Sub κ) :
    h.overSpec σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.overSpec σ κ S) :=
  h.e_inj κ (by simp only [h.subInProof_71, h.eqvInProof_3, SubmoduleSystem.Hom.app_map])

end Ext

end ZeroFreeHalfPlane.Field
