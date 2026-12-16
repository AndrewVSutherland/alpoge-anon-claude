module
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {σ A : Type} [CommRing A] [Algebra k A]

private theorem aevalEqWittVector_5 (y : σ → WittVector p A) (G : MvPolynomial σ ℤ) :
    aeval (fun l => (y l).coeff 0) (map (Int.castRingHom k) G) =
      WittVector.constantCoeff (aeval y G) := by
  have : ((aeval fun l => (y l).coeff 0 : MvPolynomial σ k →ₐ[k] A) : _ →+* A).comp
      (map (Int.castRingHom k)) = WittVector.constantCoeff.comp (aeval y).toRingHom :=
    ringHom_ext (fun r => by simp) fun i => by simp [WittVector.constantCoeff_apply]
  exact RingHom.congr_fun this G

theorem baseWittVector : ToBaseCondition := by
  intro hW p _ k _ _ 𝒞 J 𝒮 𝒜 ρ A _ _ y hy hJImpl
  let ξ : 𝒮.Base →+* WittVector p A := ρ.toBase.liftOfSurjective ρ.surjectiveIdealSpan
    ⟨(aeval y).toRingHom, fun G hG => by
      rw [ρ.hRingHomIdentity] at hG
      exact hy G hG⟩
  have hξ (G) : ξ (ρ.toBase G) = aeval y G := RingHom.liftOfSurjective_comp_apply _ _ _ G
  have hkerImpl : RingHom.ker ρ.mvPolynomialRed ≤
      RingHom.ker (aeval fun l => (y l).coeff 0 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) := by
    rw [ρ.hRingHomEqCastRingHom]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) fun G hG => hJImpl G hG
    simp [RingHom.mem_ker, aevalEqWittVector_5, hy F hF]
  let x : 𝒮.Red →ₐ[k] A := ρ.mvPolynomialRed.liftOfSurjective ρ.surjectiveInProof_6
    (aeval fun l => (y l).coeff 0) fun G hG => hkerImpl hG
  have hx (G) : x (ρ.mvPolynomialRed G) = aeval (fun l => (y l).coeff 0) G :=
    AlgHom.liftOfSurjective_apply _ _ _ _ G
  have hred (G) : x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0 := by
    rw [ρ.hRedEqCastRingHom, hx, aevalEqWittVector_5, WittVector.constantCoeff_apply]
  have hcomp : WittVector.constantCoeff.comp ξ = (x : 𝒮.Red →+* A).comp 𝒮.red := by
    ext a
    obtain ⟨G, rfl⟩ := ρ.surjectiveIdealSpan a
    rw [RingHom.comp_apply, RingHom.comp_apply, hξ, WittVector.constantCoeff_apply]
    exact (hred G).symm
  refine ⟨x, fun a => (ξ a).coeff 1, ?_, fun l => by simp [hx], hred, fun G => by simp only [hξ]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP A p := charP_of_injective_algebraMap' k p
  rw [← hcomp]
  exact (hW p A).comp ξ

end Arithmetic.AbelianHeights.PDerivationLifts
