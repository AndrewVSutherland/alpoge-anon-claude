import Mathlib

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData.BasisApplyEquivTheory

open Module
open scoped TensorProduct

theorem smoothInProof_6 {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (hspImpl : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (hspImpl ▸ le_rfl)
  let prodEvalIdentity : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (prodEvalIdentity i) = b' i := by
    intro i
    simp [ψ, prodEvalIdentity, b', Algebra.TensorProduct.basis_apply]
  have hlinImpl : ψ.toLinearMap = (prodEvalIdentity.equiv b' (Equiv.refl κ)).toLinearMap :=
    prodEvalIdentity.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = prodEvalIdentity.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun hlinImpl x
    rw [h]
    exact (prodEvalIdentity.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData.BasisApplyEquivTheory
