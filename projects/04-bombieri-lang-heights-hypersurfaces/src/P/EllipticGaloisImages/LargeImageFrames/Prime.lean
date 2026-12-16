module
public import P.EllipticGaloisImages.LargeImageFrames.JInvDistinct
public import P.EllipticGaloisImages.LargeImageFrames.PBound
public import P.EllipticGaloisImages.LargeImageFrames.ZModIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgClosedLift
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurveIntermediateField
public import P.EllipticGaloisImages.LargeImageFrames.ZModNeRelIndex
public import P.EllipticGaloisImages.LargeImageFrames.ZModMemG
public import P.EllipticGaloisImages.LargeImageFrames.TraceTransposeDetTranspose

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem primeInProof_21 : CorollariesCondition_117 := by
  intro hTB hVC conjInProof_3 hValueEqZero_19 B hB F _ _ W p hΔ hValueNonneg_31 hp hPBound h2InProof_3 hBLtP hbig
  have : Fact p.Prime := ⟨hp⟩
  have hMulLeAdd := jInvNeZero hΔ hValueNonneg_31
  have hj₁ := jInvDistinct hΔ hValueNonneg_31
  have hSliceNeNe := valueNeZero_231 hMulLeAdd hj₁
  obtain ⟨eVImpl, heVImpl, -⟩ := hTB (intermediateFieldInProof_78 W) (weierstrassCurveIntermediateField W) p hSliceNeNe (by omega)
  obtain ⟨eW, heW, ρ, hrel, hLtInProof_10⟩ :=
    zModIdentity_151 hVC hSliceNeNe hΔ (algebraMapEqJInv hMulLeAdd hj₁) hMulLeAdd hj₁ heVImpl
  have hKLeF : finrank (intermediateFieldInProof_78 W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (intermediateFieldInProof_78 W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨intermediateFieldInProof_78 W, inferInstance, inferInstance, weierstrassCurveIntermediateField W, finrankBound_52 W, hSliceNeNe,
    isAlgClosedLift_2 hSliceNeNe hΔ (algebraMapEqJInv hMulLeAdd hj₁) hValueNonneg_31, intermediateFieldIdentity_33 hMulLeAdd hj₁, ?_⟩
  have hG : ((algebraicClosureZMod_2 heVImpl).comp ρ).range ≤ (algebraicClosureZMod_2 heVImpl).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases zModNeRelIndex conjInProof_3 hValueEqZero_19 hPBound (algebraicClosureZMod_2 heVImpl).range with hSLImpl | ⟨J, hHW_3, hJImpl, hMulIdentity_10⟩ | ⟨H, v, hvImpl, hHG, hHEqSpan⟩
  · refine absurd (monoidHomMemRange heW (zModMemG conjInProof_3 hPBound fun g => ?_)) hbig
    have hMatrixBound_25 : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (algebraicClosureZMod_2 heVImpl).range := by
      rintro _ ⟨g, rfl⟩
      exact hSLImpl g
    have hlt : ((algebraicClosureZMod_2 heVImpl).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right hMatrixBound_25 Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := zModMemH conjInProof_3 hPBound _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases hLtInProof_10 σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact traceTransposeDetTranspose heVImpl hHW_3 hJImpl hMulIdentity_10
  · exfalso
    have hHW : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases subgroupIff_4.mp hg with hg | hg
      · exact hHEqSpan g hg
      · obtain ⟨c, hc⟩ := hHEqSpan _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((algebraicClosureZMod_2 heVImpl).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (algebraicClosureZMod_2 heW) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, subgroupIff_4]
      rcases hLtInProof_10 σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (algebraicClosureZMod_2 heW)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (algebraicClosureZMod_2 heW)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := pBound_6 hB hΔ hValueNonneg_31 heW _ hvImpl hHW hm
    omega

end Corollaries.LargeModPImage
