import P.ArithmeticMiyaokaYau.ResidueFieldModels.ArithmeticSchemeSetting6Lift
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.TransLe
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal
namespace schemeGenus
theorem finrankIdentity_3 {E K V : Type} [Field E] [Field K] [Algebra E K] [AddCommGroup V] [Module K V] [Module E V]
    [IsScalarTower E K V] {ω : V} (hω : Function.Bijective fun φ : K => φ • ω) {S : Submodule E V} {n : ℕ}
    {s : Fin n → K} (hs : LinearIndependent E s) (h : ∀ φ : K, φ • ω ∈ S ↔ φ ∈ Submodule.span E (.range s)) :
    finrank E S = n := by
  let Φ : K ≃ₗ[E] V := .ofBijective ((LinearMap.toSpanSingleton K V ω).restrictScalars E) hω
  have e : S = (Submodule.span E (.range s)).map (Φ : K →ₗ[E] V) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (Φ : K →ₗ[E] V)) Φ.surjective S]
    exact congrArg _ (Submodule.ext h)
  rw [e, Φ.finrank_map_eq, finrank_span_eq_card hs, Fintype.card_fin]
end schemeGenus
open schemeGenus
theorem schemeGenus : BoundedDegreeCondition_15 := by
  intro k E _ _ C hg
  have hK := (k.uniformMordellCountSharpEqRoot E C).1
  obtain ⟨t, ht, hfd⟩ := hK.1
  obtain ⟨d, d1, -, hp, hf, -⟩ := Scheme.mvPolynomialField k.toCMFieldPropertiesCentreSmoothCurve E C t ht
  obtain ⟨hex, hb⟩ := arithmeticSchemeSetting_6.mulEqMaximalIdeal k hK d1
  obtain ⟨g, s, hs⟩ := hex 1
  obtain rfl : C.genus = g := finrankIdentity_3 ((k.mvPolynomialInProof_17 E C.field hK.1).2.2 t ⟨ht, inferInstance⟩) hs.1
    fun φ => (hf φ).trans (hs.2 φ)
  refine ⟨finrankIdentity_3 (transLe.bijectiveGtSmoothCurve C k ht 1) hs.1 fun φ => (hp 1 φ).trans (hs.2 φ), fun m hm => ?_⟩
  obtain ⟨e, he⟩ := hb _ s hs hg m hm
  exact finrankIdentity_3 (transLe.bijectiveGtSmoothCurve C k ht m) he.1 fun φ => (hp m φ).trans (he.2 φ)
end Arithmetic.Parshin.SchemeSetting
