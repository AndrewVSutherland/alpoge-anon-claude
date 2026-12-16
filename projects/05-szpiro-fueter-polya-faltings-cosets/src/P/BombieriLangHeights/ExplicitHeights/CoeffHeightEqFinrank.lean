import P.BombieriLangHeights.ExplicitHeights.AllDegreesForm
import P.BombieriLangHeights.ExplicitHeights.HeightEqFinrank

noncomputable section
namespace Arithmetic.ExplicitHeights.UnivCondition_2
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem coeffHeightEqFinrank {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    TangentFormHeights.coeffHeightImpl (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * TangentFormHeights.coeffHeightImpl f := by
  have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
  let e : (Σ i, (map (algebraMap k F) (f i)).support) ≃ Σ i, (f i).support :=
    Equiv.sigmaCongrRight fun i =>
      Equiv.subtypeEquivRight fun m => by rw [support_map_of_injective _ hinj]
  have h : (fun p : Σ i, (map (algebraMap k F) (f i)).support =>
      (map (algebraMap k F) (f p.1)).coeff p.2) =
      (fun p : Σ i, (f i).support => algebraMap k F ((f p.1).coeff p.2)) ∘ e := by
    ext ⟨i, m⟩
    simp only [Function.comp_apply, coeff_map]
    rfl
  rw [TangentFormHeights.coeffHeightImpl, TangentFormHeights.coeffHeightImpl, h, Height.logHeight_comp_equiv, heightEqFinrank]

end Arithmetic.ExplicitHeights.UnivCondition_2
