import P.NumberFieldHouses.RestrictionOfScalars.PrimesMatrix
import P.NumberFieldHouses.RestrictionOfScalars.MatrixMatrixEqSumSingleLe

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

private theorem matrixEqX (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrixInProof_101 ℓ (1 : Matrix ι ι ℤ) X
  rw [SubmoduleSystem.Sub.matrixEqS] at h
  simpa [intMatrixCast] using h

private theorem xIdentity_19 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httImpl : t' * t = 1) (X : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, httImpl, matrixEqX]

private theorem opSupSupEqRightLe (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toSubmoduleSystem.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def subInProof_157 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httImpl : t' * t = 1) : (B.pl ℓ).T.toSubmoduleSystem.Sub ι ≃o (B.pl ℓ).T.toSubmoduleSystem.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := xIdentity_19 ℓ httImpl
  right_inv := xIdentity_19 ℓ (mul_eq_one_comm.1 httImpl)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, opSupSupEqRightLe ℓ t⟩
    simpa only [Equiv.coe_fn_mk, xIdentity_19 ℓ httImpl] using opSupSupEqRightLe ℓ t' h

private theorem toLinearMapIdentity (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httImpl : t' * t = 1) (S : B.M.Sub ι) : B.grpOver ℓ (S.map (mvPolynomialFractionRing t)) = B.op ℓ t (B.grpOver ℓ S) := by
  refine le_antisymm ?_ (B.matrixSub_2 ℓ t S)
  have hS : (S.map (mvPolynomialFractionRing t)).map (mvPolynomialFractionRing t') = S := by
    rw [SubmoduleSystem.Sub.hIdentity, mvPolynomialFractionRing, mvPolynomialFractionRing, ← Matrix.map_mul, httImpl, Matrix.map_one _ (map_zero _) (map_one _),
      SubmoduleSystem.Sub.matrixEqS]
  calc B.grpOver ℓ (S.map (mvPolynomialFractionRing t))
      = B.op ℓ t (B.op ℓ t' (B.grpOver ℓ (S.map (mvPolynomialFractionRing t)))) :=
        (xIdentity_19 ℓ (mul_eq_one_comm.1 httImpl) _).symm
    _ ≤ B.op ℓ t (B.grpOver ℓ ((S.map (mvPolynomialFractionRing t)).map (mvPolynomialFractionRing t'))) := opSupSupEqRightLe ℓ t (B.matrixSub_2 ℓ t' _)
    _ = B.op ℓ t (B.grpOver ℓ S) := by rw [hS]

private theorem primesMatrix_6 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (httImpl : t' * t = 1) (X Y : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.primesMatrix ℓ t X Y) ?_
  have := h.primesMatrix ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [xIdentity_19 ℓ httImpl, xIdentity_19 ℓ httImpl] at this

private theorem powMemSubmodule_6 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (httImpl : t' * t = 1) (n : B.X ℓ) (hn : B.MatrixCondition_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.matrixMatrixEqSumSingleLe ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (xIdentity_19 ℓ (mul_eq_one_comm.1 httImpl) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := opSupSupEqRightLe ℓ t (B.matrixMatrixEqSumSingleLe ℓ t' n hn)

theorem primesMatrix_3 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (httImpl : t' * t = 1) (hn : B.MatrixCondition_4 ℓ n) :
    B.grpOverPrimes ℓ (S.map (mvPolynomialFractionRing t) : B.M.Sub ι) n = B.grpOverPrimes ℓ S n := by
  have hX := (B.hGrpOverIdentity ℓ S).1.1
  unfold NumberFieldPrimesPlaceDegData.grpOverPrimes ClosedSubmoduleSystem.limUnderAtTop_2
  rw [toLinearMapIdentity ℓ httImpl]
  congr 1
  funext φ
  unfold ClosedSubmoduleSystem.comapDistinct
  rw [← h.primesMatrix_2 ℓ t (-φ) hX]
  conv_lhs => rw [← powMemSubmodule_6 ℓ httImpl n hn]
  have hinf := (subInProof_157 ℓ httImpl).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.scale (-φ) (B.grpOver ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, primesMatrix_6 h ℓ httImpl, primesMatrix_6 h ℓ httImpl]

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm
