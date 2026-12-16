module
public import P.AbcRelativeForms.PlaceDeformations.LinearOrderArchPlaceData

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial NumberField IsDedekindDomain Arithmetic.One Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide

private theorem valueEqZero_794 (hlinImpl : NumberFieldValuationIdentity_2) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) :
    valuationIdentity_5 x₀ (0 : Fin d → ℚ) = 0 := by
  have h := hlinImpl F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem valuationIdentityIdentity_55 (hlinImpl : NumberFieldValuationIdentity_2) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    valuationIdentity_5 x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * valuationIdentity_5 x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using valueEqZero_794 hlinImpl x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hlinImpl F d x₀ (c a) (u a), ih]

private theorem mulEqSum_3 {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem matrixEqAlgebraMap_2 (hlinImpl : NumberFieldValuationIdentity_2) {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) :
    matrixInProof_164 x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * matrixInProof_164 x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [matrixInProof_164, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
  rw [mulEqSum_3, valuationIdentityIdentity_55 hlinImpl x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem matrixDetMul : ArithmeticVariantsCondition_28 := by
  intro hlinImpl F L _ _ _ _ d s x₀ ψ C v
  rw [matrixEqAlgebraMap_2 hlinImpl, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end Arithmetic.Variants.Toolkit.SymbolBound
