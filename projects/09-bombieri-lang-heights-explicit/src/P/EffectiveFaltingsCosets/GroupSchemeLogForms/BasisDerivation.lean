module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

namespace Arithmetic.V.LastSumUnivCastSuccTheory

open MvPolynomial

variable (k : ℕ)

def FractionRingMvPolynomialCarrier_3 : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (FractionRingMvPolynomialCarrier_3 k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (FractionRingMvPolynomialCarrier_3 k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (FractionRingMvPolynomialCarrier_3 k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def basisInProof_4 : Module.Basis (Fin k) (FractionRingMvPolynomialCarrier_3 k) Ω[FractionRingMvPolynomialCarrier_3 k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def basisDerivation_5 :
    Module.Basis (Fin k) (FractionRingMvPolynomialCarrier_3 k) (Derivation ℚ (FractionRingMvPolynomialCarrier_3 k) (FractionRingMvPolynomialCarrier_3 k)) :=
  (basisInProof_4 k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (FractionRingMvPolynomialCarrier_3 k))

theorem basisDerivationIdentity (i j : Fin k) :
    basisDerivation_5 k j (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, basisDerivation_5 k j y = (basisInProof_4 k).dualBasis j (KaehlerDifferential.D ℚ (FractionRingMvPolynomialCarrier_3 k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (FractionRingMvPolynomialCarrier_3 k) (algebraMap (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) (X i)) =
      basisInProof_4 k i := by
    rw [basisInProof_4, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end Arithmetic.V.LastSumUnivCastSuccTheory
