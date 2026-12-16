module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import P.EllipticGaloisImages.TateParameters.JInvIdentity

@[expose] public section

namespace Corollaries.LargeModPImage


open AbcStatement UpperHalfPlane
open scoped MatrixGroups

private lemma algebraMapIdentity_468 {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : NumberFieldMvPolynomialCondition F M W p κ ζ) :
    modularFormDiscriminant P.τ = κ (algebraMap F M (jInv W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hValueNeZero_15 : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [jInvIdentity cardCondition_2.2.2.2.1 _ hValueNeZero_15 Λ hΛ P.τ hτ]
  simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem algebraMapEqIsPrimitiveRoot {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = modularFormDiscriminant τ) (h0 : j ≠ 0)
    (h1728 : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : NumberFieldMvPolynomialCondition L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ jInv W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have hjW : jInv (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [jInv, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, fractionRingMvPolynomial_13, iN, iA, frameFrame, hProdMemIdentity, κ, ζ, Wf, e, τ', hPolynomialGtAlgebraMap, -, hζ, hκ, -, he, submoduleSpanInProof_52, hcyc, -⟩ :=
    cardConditionModularForm L _ _ ι p hΔ hΔ hp
  let P : NumberFieldMvPolynomialCondition L M (Wf 0) p κ ζ :=
    { e := e 0
      injectiveInProof_7 := (he 0).1
      hTMemRange := (he 0).2
      τ := τ' 0
      lattice := submoduleSpanInProof_52 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have hValueNonneg_26 : (Wf 0).Δ ≠ 0 := by rw [hPolynomialGtAlgebraMap]; exact hΔ
  have hValuationEqBy_3 : modularFormDiscriminant τ = modularFormDiscriminant P.τ := by
    rw [algebraMapIdentity_468 hValueNonneg_26 P, hPolynomialGtAlgebraMap, hjW, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (cardCondition_2.1.2 τ P.τ).1 hValuationEqBy_3
  exact ⟨M, fractionRingMvPolynomial_13, iN, iA, frameFrame, hProdMemIdentity, κ, ζ, Wf 0, P, γ, hκ, hζ, hValueNonneg_26, by rw [hPolynomialGtAlgebraMap]; exact hjW, hγ.symm⟩

end Corollaries.LargeModPImage
