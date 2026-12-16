module
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition
public import P.ThetaNullHeights.SiegelMatrices.Derivation

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Complex Arithmetic.MatrixConditionSubmonoidSingleData

variable {g : ℕ}

def subalgebraInProof_38 (g M : ℕ) : Subalgebra ℚ (FractionRingSubalgebraOpensCarrier g) :=
  (subalgebraSubalgebraOpens g M).map (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))

def subfieldInProof_29 (g M : ℕ) : Subfield (FractionRingSubalgebraOpensCarrier g) :=
  Subfield.closure (subalgebraInProof_38 g M : Set (FractionRingSubalgebraOpensCarrier g))

def subalgebraOpens_6 (M : ℕ) (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) : subalgebraOpens g :=
  ∑ σ, (n σ : subalgebraOpens g) * (expInProof_16 M σ).1

def algebraMapSubalgebraOpens_7 (t : arithmeticAbelianHeights_4 g) : FractionRingSubalgebraOpensCarrier g :=
  if t = none then
    algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
      (algebraMap ℂ (subalgebraOpens g) ((2 * Real.pi * I) ^ Fintype.card (arithmeticAbelianHeights g))⁻¹ * subalgebraOpens_8 g ^ (2 * g + 3))
  else 1

def derivationInProof_16 (t : arithmeticAbelianHeights_4 g) : Derivation ℚ (FractionRingSubalgebraOpensCarrier g) (FractionRingSubalgebraOpensCarrier g) :=
  algebraMapSubalgebraOpens_7 t •
    Derivation.derivationInProof_20 (K := FractionRingSubalgebraOpensCarrier g)
      ((subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (subalgebraOpens g) (subalgebraOpens g))

theorem matrixEqAlgebraMap (F : arithmeticAbelianHeights_4 g → subalgebraOpens g) :
    (Matrix.of fun a j : arithmeticAbelianHeights_4 g => derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F j))).det =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_5 F) := by
  have hentry : ∀ a j, derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F j)) =
      algebraMapSubalgebraOpens_7 a * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
        (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [derivationInProof_16, Derivation.smul_apply, smul_eq_mul, Derivation.derivationDerivation]
    rfl
  have hmat : (Matrix.of fun a j : arithmeticAbelianHeights_4 g =>
      derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (F j))) =
      Matrix.of fun a j => algebraMapSubalgebraOpens_7 a *
        Matrix.transpose ((Matrix.of fun s t : arithmeticAbelianHeights_4 g =>
          subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (F s)).map (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [hmat, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [algebraMapSubalgebraOpens_7, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [subalgebraOpens_5, Algebra.smul_def, ← mul_assoc, subalgebraInProof_12.matrixDependent, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem subalgebraOpensMembership_4 (M : ℕ) (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) :
    subalgebraOpens_6 M n ∈ subalgebraSubalgebraOpens g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (expInProof_16 M σ).2

theorem subalgebraSubsetSubfield (g M : ℕ) :
    (subalgebraInProof_38 g M : Set (FractionRingSubalgebraOpensCarrier g)) ⊆ subfieldInProof_29 g M :=
  Subfield.subset_closure

end Arithmetic.AbelianHeights
