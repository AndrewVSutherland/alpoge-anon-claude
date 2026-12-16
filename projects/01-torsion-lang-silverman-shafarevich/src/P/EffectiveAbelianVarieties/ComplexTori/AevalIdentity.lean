import P.EffectiveAbelianVarieties.ComplexUniformization.OpensScheme

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting
variable {f f' : ℂ → ℂ → ℂ}
namespace SpecIsoNaturalityAppLECompAppLETheory

theorem aevalIdentity_11 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (AllData.specMapImpl σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, AllData.ev (AllData.specMapImpl σ ≫ x) U s = σ (AllData.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : AllData.specMapImpl σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (AllData.specMapImpl σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [AllData.ev, AllData.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (AllData.specMapImpl σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end SpecIsoNaturalityAppLECompAppLETheory

end ComplexTori.T
