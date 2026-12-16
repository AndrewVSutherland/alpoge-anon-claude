import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace AllData

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AlgebraicNumberSetting
open scoped DualNumber Polynomial
variable {K F : snocLast}
section Neron

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure OpensSurjSurjectiveData {X : OverSpecGrpGaloisData F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ Pt X σ) : Prop where
  surj : Function.Surjective u
  differentiableAtGtTop : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).xIdentity_2 V s) {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).xIdentity_2 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).xIdentity_2 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end Neron

variable [NumberField F]
end AllData
