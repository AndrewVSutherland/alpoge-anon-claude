module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial GeneratedCotangent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def LogForms.mvPolynomialInProof_64 (ω : LogForms ρ) :
    MvPolynomialHomogeneousIsData_2 fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  cardNeOne _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem IntermediateFieldAdjoinCondition_2.mvPolynomialInProof_64 {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : LogForms ρ}
    (h : IntermediateFieldAdjoinCondition_2 g θ ρ ω) : GeneratedCotangent.IntermediateFieldAdjoinCondition_2 g θ _ ω.mvPolynomialInProof_64 := by
  obtain ⟨h1, h2, -, h4, h5, h6Impl, -, h8Impl⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6Impl, fun _ => ⟨1, Arithmetic.V.EffectiveForm.boundedDegreeMvPolynomial_2 g, map_one _⟩, h8Impl⟩
  simp only [Fintype.card_unit]
  omega

def effectiveForm_11 (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (EffectiveFormImpl.effectiveForm_4 G m + 1)

end Corollaries.LogCotangent
