module
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurvePrimeNumberFieldData
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import P.EllipticGaloisImages.FrickeFunctions.XRepEqWeierstrassP
import P.EllipticGaloisImages.FrickeFunctions.Corollaries

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem periodPairEqXRep {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      modularFormDiscriminant τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → periodPair_2 k p v τ = corollariesInProof_137 k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, himImpl, he, hr, hx⟩ :=
    xRepEqWeierstrassP cRelationLinearCombination corollariesInProof_67 (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, himImpl⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v hvImpl => ?_⟩
  · rw [powIdentity_67 cardCondition_2.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := periodPairEqWeierstrassP p Λ τ rfl v
    have hP : Λ.weierstrassP (corollariesInProof_59 p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v hvImpl, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change periodPair_2 0 p v τ = corollariesInProof_137 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [corollariesInProof_137, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change periodPair_2 1 p v τ = corollariesInProof_137 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [corollariesInProof_137, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change periodPair_2 2 p v τ = corollariesInProof_137 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [corollariesInProof_137, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end Corollaries.LargeModPImage
