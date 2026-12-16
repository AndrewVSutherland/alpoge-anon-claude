module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}
def frameInProof_32 (g M : ℕ) : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) → FractionRingSubalgebraOpensCarrier g :=
  fun o => algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
    (o.elim (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) (Sum.elim (expInProof_5 M) (Sum.elim (subalgebraOpens_3 M) (subalgebraOpens_4 M))))

def frameInProof_41 (g M : ℕ) : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) → ℕ :=
  fun o => o.elim 0 (Sum.elim (fun _ => 1) (Sum.elim (fun _ => arithmeticAbelianHeights_2 g) fun _ => g + 2))

abbrev subalgebraInProof_65 (g M : ℕ) : Subalgebra ℚ (FractionRingSubalgebraOpensCarrier g) := Algebra.adjoin ℚ (Set.range (frameInProof_32 g M))

abbrev subfieldInProof_36 (g M : ℕ) : Subfield (FractionRingSubalgebraOpensCarrier g) := Subfield.closure (Set.range (frameInProof_32 g M))

end Arithmetic.AbelianHeights.SizedThetaPresentations
