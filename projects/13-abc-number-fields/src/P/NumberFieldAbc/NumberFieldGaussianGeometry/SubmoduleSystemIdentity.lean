import P.NumberFieldAbc.NumberFieldGaussianGeometry.SubFromBlocks

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem arithmeticActionIdentity_95 (f : ι → ι') (y : ι' × ComputableIrreducibleCondition F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arithmeticAction W (intMatrixCast ℚ (matrixFinrank_4 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      arithmeticAction W (intMatrixCast ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [arithmeticActionEqSum, intMatrixCast, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem arithmeticActionIdentity_93 (f : ι → ι') (y : ι' × ComputableIrreducibleCondition F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arithmeticAction W (intMatrixCast ℚ (matrixFinrank_4 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      arithmeticAction W (intMatrixCast ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [arithmeticActionEqSum, intMatrixCast, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem submoduleSystemIdentity_34 {M : SubmoduleSystem.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SubmoduleSystem.Sub.map (intMatrixCast ℚ (matrixFinrank_3 ω e ι)) Z =
        SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SubmoduleSystem.Sub.comapSubmoduleIdentity (by rw [← MatrixDegreeCalculus.castIdentity_3, matrixFinrankEqOne_2, MatrixDegreeCalculus.oneIdentity_8])
    (by rw [← MatrixDegreeCalculus.castIdentity_3, matrixFinrankEqOne, MatrixDegreeCalculus.oneIdentity_8]) Z

end Helpers

private theorem arithmeticActionMembership_15 {M : SubmoduleSystem.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => arithmeticAction M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arithmeticAction M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [arithmeticActionEqSum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem directSumSubmodulesEqEquiv_2 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    subInProof_51 parInProof_2 e (S.directSum S' : B.M.Sub (ι ⊕ κ)) =
      ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ (ComputableIrreducibleCondition F)).symm
          (ArithmeticGaussianGeometry.directSumSubspace (subInProof_51 parInProof_2 e S) (subInProof_51 parInProof_2 e S')) := by
  unfold subInProof_51
  rw [StableProdCongrApplyTheory.directSumSubmodulesEqEquiv parInProof_2.st]
  dsimp only [ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.directSumSubspace]
  rw [submoduleSystemIdentity_34, submoduleSystemIdentity_34, submoduleSystemIdentity_34]
  refine SubmoduleSystem.Sub.aEqB fun y => ?_
  rw [MatrixDegreeCalculus.iffSub, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction,
      SubmoduleSystem.Sub.directSumSubmodulesIffInl,
    SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.directSumSubmodulesIffInl, MatrixDegreeCalculus.iffSub, MatrixDegreeCalculus.iffSub, SubmoduleSystem.Sub.directSumSubmodulesIffInl,
        SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    arithmeticActionIdentity_95 ω e (Sum.inl : ι → ι ⊕ κ),
        arithmeticActionIdentity_95 ω e (Sum.inr : κ → ι ⊕ κ),
    arithmeticActionIdentity_93 ω e (Sum.inl : ι → ι ⊕ κ),
        arithmeticActionIdentity_93 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem actIdentity_8 (g : renamingGroup MixedAlphabetIndex) (S : B.M.Sub ι) :
    subInProof_51 parInProof_2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (subInProof_51 parInProof_2 e S) := by
  unfold subInProof_51
  rw [parInProof_2.act, ← WordSumSumSumCommTheory.appIdentity_23]
  exact ((A.act.hom g).app_map _ _).symm

theorem submoduleSystemIdentity_25 (U : A.M.Sub Unit) : subInProof_51 parInProof_2 e (B.ext U) = SubmoduleSystem.Sub.pi fun _ :
    ComputableIrreducibleCondition F => U := by
  classical
  unfold subInProof_51
  rw [parInProof_2.zEqW]
  dsimp only [ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.directSumSubspace]
  rw [submoduleSystemIdentity_34]
  refine SubmoduleSystem.Sub.aEqB fun y => ?_
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIff, SubmoduleSystem.Sub.submoduleSystemIff, SubmoduleSystem.Sub.submoduleSystemIff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arithmeticAction A.M.W (intMatrixCast ℚ (matrixFinrank_4 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arithmeticAction A.M.W (intMatrixCast ℚ (matrixFinrank_3 ω e Unit))
        (arithmeticAction A.M.W (intMatrixCast ℚ (matrixFinrank_4 ω e Unit)) y) = y := by
      rw [arithmeticActionIdentity_4, ← MatrixDegreeCalculus.castIdentity_3, matrixFinrankEqOne_2, MatrixDegreeCalculus.oneIdentity_8, arithmeticActionEqEval]
    rw [← hy]
    exact arithmeticActionMembership_15 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => arithmeticActionMembership_15 U _ y hz (Sum.inl ((), q)),
      fun q => arithmeticActionMembership_15 U _ y hz (Sum.inr ((), q))⟩

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
