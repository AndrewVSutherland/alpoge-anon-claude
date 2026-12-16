import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section
namespace Arithmetic.LevelSeven.Field
open NumberField IsDedekindDomain TwoAdicEighthPowers

def ContainsSpecialLinearTopCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | IsNondegenerateZeroSum s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def NumberFieldHeightOneSpectrum_43 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ IsNondegenerateZeroSum s ∧ (BoxCondition_2 fun j => algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite

def ArithmeticConditionCondition_86 : Prop := ∀ A, CastRingHomSeparableCondition_4 A → NumberFieldHeightOneSpectrum_43
def NumberFieldBasisCondition : Prop := ∀ e C G G' A, ArithmeticCondition_3 e C G G' A → NumberFieldHeightOneSpectrum_43 → ContainsSpecialLinearTopCondition

end Arithmetic.LevelSeven.Field
