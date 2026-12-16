import P.NumberFieldAbc.NumberFieldGaussianGeometry.SubmoduleSystemIdentity
import P.NumberFieldAbc.NumberFieldGaussianGeometry.PrimesMatrix2
import P.NumberFieldAbc.NumberFieldGaussianGeometry.DegBound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

section Cut
variable {A : ArithmeticGaussianGeometry} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem submoduleSystemEqFlat (X : A.M.Sub ((ι ⊕ κ) × n)) :
    SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_109 n (inclRightMatrix ι κ))) X = ArithmeticGaussianGeometry.flat (ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ n) X) := by
  refine SubmoduleSystem.Sub.aEqB fun y => ?_
  simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, StableProdCongrApplyTheory.arithmeticActionIdentity_70, MatrixDegreeCalculus.arithmeticActionCastRingHom, MatrixDegreeCalculus.iffSub]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem evalDistinctEqElim (X : A.M.Sub ((ι ⊕ κ) × n)) :
    ArithmeticGaussianGeometry.rationalImage (matrixInProof_109 n (projLeftMatrix ι κ)) X = ArithmeticGaussianGeometry.firstProjection (ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib ι κ n) X) := by
  refine SubmoduleSystem.Sub.aEqB fun y => ?_
  dsimp only [ArithmeticGaussianGeometry.rationalImage]
  rw [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatrixDegreeCalculus.iffSub.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApplyTheory.arithmeticActionIdentity_70, MatrixDegreeCalculus.arithmeticActionEqInl]
  · rintro ⟨x, hx, rfl⟩
    rw [MatrixDegreeCalculus.iffSub] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApplyTheory.arithmeticActionIdentity_70, MatrixDegreeCalculus.arithmeticActionEqInl]
end Cut

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem finrankIdentity_48 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.globalImageDefect (matrixInProof_109 (ComputableIrreducibleCondition F) t) (subInProof_51 parInProof_2 e S) = 2 * finrank ℚ F * B.rankLeMinpoly t S := by
  simp only [ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.toRealIdentity, matrixEqFinrank_3, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, NumberFieldPrimesPlaceDegData.rankLeMinpoly, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def degFinrank (d : ArakelovDegree A) (he : ReprExpCondition e) : NumberFieldDegSubDegData d B where
  deg S := d.deg (subInProof_51 parInProof_2 e S) / (2 * finrank ℚ F)
  summable t S hS := StableProdCongrApplyTheory.summableFinrankNe parInProof_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (wordInProof_2 parInProof_2 e hS)) (by positivity)
  directSumSubmodules S S' hS hS' := by
    rw [directSumSubmodulesEqEquiv_2, d.reindex _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (wordInProof_2 parInProof_2 e hS) (wordInProof_2 parInProof_2 e hS')),
      d.directSum _ _ (wordInProof_2 parInProof_2 e hS) (wordInProof_2 parInProof_2 e hS'), add_div]
  reindex f S hS := by
    rw [matrixEqProdCongr, d.reindex _ _ (wordInProof_2 parInProof_2 e hS)]
  act g := fun S hS => by
    rw [actIdentity_8, d.act _ _ (wordInProof_2 parInProof_2 e hS)]
  evalDistinct g S hS hg := by
    have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (ComputableIrreducibleCondition F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.rationalImage (matrixInProof_109 (ComputableIrreducibleCondition F) g) (subInProof_51 parInProof_2 e S) (wordInProof_2 parInProof_2 e hS)
      (StableProdCongrApplyTheory.injectiveMulVec_6 hg)
    rw [← matrixEqEvalDistinct_2, StableProdCongrApplyTheory.leAntisymmSupLeEq_3, StableProdCongrApplyTheory.cardIdentity_50,
      finrankIdentity_48, finrankIdentity_10, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := wordInProof_2 parInProof_2 e hS
    have h := d.cut _ (ArithmeticGaussianGeometry.subInProof_16 (reindexMatrix ℚ (Equiv.sumProdDistrib _ _ (ComputableIrreducibleCondition F))) hX)
    rw [d.reindex _ _ hX, StableProdCongrApplyTheory.equivIdentity_11, finrankIdentity_48, ← submoduleSystemEqFlat,
      ← evalDistinctEqElim, ← comapSubmoduleEqSubmoduleSystem, ← matrixEqEvalDistinct_2] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  matrixSub_7 g S c hS hg hc := degBoundInProof_9 parInProof_2 e d he g S c hS hg hc
  hDegIdentity U hU := by
    rw [submoduleSystemIdentity_25, MatrixDegreeCalculus.subEqDeg d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
    push_cast
    field_simp
    ring

theorem degFinrankEqDeg (d : ArakelovDegree A) (he : ReprExpCondition e) (S : B.M.Sub ι) :
    (degFinrank parInProof_2 e d he).deg S = d.deg (subInProof_51 parInProof_2 e S) / (2 * finrank ℚ F) :=
  rfl

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
