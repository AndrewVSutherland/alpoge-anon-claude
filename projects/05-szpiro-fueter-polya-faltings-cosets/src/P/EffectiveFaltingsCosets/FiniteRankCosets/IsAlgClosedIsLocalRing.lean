module
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialConditionCondition

theorem isAlgClosedIsLocalRing_2 {E : Type} [Field E] [IsAlgClosed E] (O : ValuationSubring E) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hmo hirr => ?_
  obtain ⟨q, hqp, hPolynomialIntegral, hPolynomialLiftsAndDegreeEqAndMonic_5⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n =>
      IsLocalRing.residue_surjective (p.coeff n)) hmo
  have hdegImpl : (q.map (algebraMap O E)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective O E), hPolynomialIntegral]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdegImpl
  have hint : IsIntegral O a := ⟨q, hPolynomialLiftsAndDegreeEqAndMonic_5, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at ha⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨IsLocalRing.residue O b, ?_⟩
  have hb : q.eval b = 0 := by
    apply (IsFractionRing.injective O E)
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact ha
  rw [← hqp, Polynomial.eval_map, Polynomial.eval₂_hom, hb, map_zero]

end PolynomialConditionCondition
end Corollaries.LogCotangent
