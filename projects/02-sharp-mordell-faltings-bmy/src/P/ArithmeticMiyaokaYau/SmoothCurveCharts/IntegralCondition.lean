import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Chart6
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.MvPolynomialField

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve TopologicalSpace
open scoped TensorProduct

open integralCondition_2 in
theorem integralCondition_6 : IntegralCondition_4 := by
  intro evalEqPow hI hP hC hS hL hF E _ _ C 𝒳 f i m hM hm
  have hf : IsFunctionFieldImpl E C.field := (evalEqPow.uniformMordellCountSharpEqRoot E C).1
  obtain ⟨t, ht, -⟩ := hf.1
  obtain ⟨d, h1, hD, hreg, -⟩ := Scheme.mvPolynomialField evalEqPow.toCMFieldPropertiesCentreSmoothCurve E C t ht
  obtain ⟨hA, hH⟩ := hF E C 𝒳 f i m hM hm d t ht h1 hD
  obtain ⟨M, lamInProof_80, hfg, hspanImpl⟩ := hL E C.field hf d t m ht h1 hD hm hA
  let L := LinearMap.toSpanSingleton C.field _ (power E m (D E C.field t))
  have hL : ∀ φ, L φ = φ • power E m (D E C.field t) := fun _ => rfl
  have hb := bijectiveGtSmoothCurve evalEqPow ht m
  have hsetImpl : (submoduleField C f i m : Set _) = L '' M := by
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    rw [lamInProof_80]
    exact (hH φ).trans (Function.Injective.mem_set_image (f := L) hb.1).symm
  refine ⟨fun U δ hU hNeInProof => ?_, ringHomIffBind hP hM h1 hD m, fun ω => ⟨fun hω y => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).mp hNeInProof
    have h := specIdentity hI hM hy
    obtain ⟨_, e, hg, -, hr, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨B, θ, -, -, hθ⟩ := chartImpl hP hM h1 hD h hU
    exact ⟨h, fun a b hab => germ_injective_of_isIntegral 𝒳 _ g (e.injective (by rw [hr U g h, hr U g h, hab])),
      _, (hθ _).mpr rfl, fun ϑ => (hθ ϑ).mp⟩
  · obtain ⟨U, h, ϑ, hy, hU⟩ := ringHomLeIdeal hI hP hM h1 hD y
    obtain ⟨a, ha⟩ := (ringHomIffBind hP hM h1 hD m ω).mp hω U h ϑ hU
    exact ⟨U, h, ϑ, a, hy, hU, ha⟩
  · obtain ⟨φ, rfl⟩ := hb.2 ω
    exact (hH φ).mpr (basicFin evalEqPow hP hC hS hM ht h1 hD hm φ H)
  · have : submoduleField C f i m = M.map (L.restrictScalars (𝓞 E)) := SetLike.coe_injective hsetImpl
    rw [Module.Finite.iff_fg, this]
    exact hfg.map _
  · have h2 : Submodule.span E (submoduleField C f i m : Set _) =
        (Submodule.span E (M : Set C.field)).map (L.restrictScalars E) := by
      rw [hsetImpl, Submodule.map_span]
      rfl
    rw [h2]
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    refine Iff.trans ?_ ((hreg m φ).trans (hspanImpl φ)).symm
    exact Function.Injective.mem_set_image (f := L) hb.1

end Arithmetic.Parshin.SchemeSetting
