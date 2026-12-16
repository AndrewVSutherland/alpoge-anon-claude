import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.ComplexUniformization.RingAutAlgebraicNumbers
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting
variable {p : Fin 6 → ℂ × ℂ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem existsIsAlgClosureAlgebraicNumbers (e : AlgebraicNumbers →+* ℂ) {K : snocLast} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : DualCondition K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : AlgebraicNumbers →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' AlgebraicNumbers x) := fun x =>
    (ψ.restrictNormal_commutes AlgebraicNumbers x).symm
  exact ⟨⟨(ψ.restrictNormal' AlgebraicNumbers).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem algebraMapIdentity_24 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M AlgebraicNumbers)) = e.comp (algebraMap M AlgebraicNumbers) :=
  RingHom.ext fun z => hσ z z.2

end ComplexTori.T
