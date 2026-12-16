import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

namespace Arithmetic.MilnorWood.VolumePositivity

theorem submoduleSubsetSpan_4 : ModelConditionCondition_38 := by
  intro hL comonInProof argumentInProof_40 midInProof_2 n X _ U V φ B s t hU hφ hB hs xInProof_13
  obtain ⟨⟨J, hUV⟩, h, hh, listHeightLog⟩ := xInProof_13
  obtain ⟨hV, hbasisInProof, dvdRefl, -⟩ := hL.change (n + 1) X U V J hU hUV
  have hSubmoduleIdentity_22 : V.ContinuousOnClosedBallCondition V.α := Submodule.subset_span (hL.detIdentityZeroLeOne (n + 1) X V hV.1).2.2.2.2.2.2.1
  have hResidueField : V.ContinuousOnClosedBallCondition φ := dvdRefl φ hφ
  have hSubmoduleIdentity_46 : V.ContinuousOnClosedBallCondition B := Submodule.subset_span (hbasisInProof B hB)
  have hψ : V.ContinuousOnClosedBallCondition (V.α + (s * t) • B) :=
    Submodule.add_mem _ hSubmoduleIdentity_22 (Submodule.smul_mem _ _ hSubmoduleIdentity_46)
  have hβ : V.ContinuousOnClosedBallCondition (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hResidueField) hSubmoduleIdentity_22
  have hNInProof_4 : V.EffectiveFormImpl (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, listHeightLog⟩
  have hmono := (comonInProof n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ hNInProof_4 1 zero_le_one
  have hsecImpl := (midInProof_2 n X V hV).2.2 B (hbasisInProof B hB) (s * t)
  have hTU : U.ContinuousOnClosedBallCondition (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (comonInProof n X V (φ + t • B) hV (dvdRefl _ hTU)).2.1 s hs
  have hch := (argumentInProof_40 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.asIdealEqP : ℝ) + (s * t) * ((n + 1) * V.sSupEvalIdentity B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.integralIdentity (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end Arithmetic.MilnorWood.VolumePositivity
