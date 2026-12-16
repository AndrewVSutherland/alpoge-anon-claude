module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.FieldRangeEqAnalyticAt
public import P.EllipticGaloisImages.LargeImageFrames.HeightOneSpectrumMemMul
public import P.EllipticGaloisImages.NonSplitCartan.HeightOneSpectrumMemMul
public import P.EllipticGaloisImages.NonSplitCartan.PosHA
public import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical

theorem hlengthDet : CorollariesCondition_134 := by
  intro hlength L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo hZImpl
  obtain ⟨N, A, r, b, β, n, m, R, hR, coeEvalRingHom⟩ := hlength p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, algebraMapInProof_174, hΔ, hjW, isSymmInProof_32, hκ',
    fieldRangeInProof_5, hρ, kInProof, hH, nhdsInProof, hle, germInProof_15⟩ := fieldRangeEqAnalyticAt ι hp τ j ξ hτ hR coeEvalRingHom ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hSphereMembership, hsize⟩ := heightOneSpectrumMemMul ι hp τ j ξ hτ hζ algebraMapInProof_174 hΔ P hjW γ₀ isSymmInProof_32 κ' hκ' fieldRangeInProof_5 hR
    ψ rfl e hle H hH nhdsInProof germInProof_15 ρ hρ kInProof Z g hZImpl
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if AsIdealComapCondition w' w then g w * asIdealRamificationIdx (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (hZImpl w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have overInProof_24 := posHA M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) kInProof hS0 hSphereMembership hsize
  rw [algebraMapIdentity_10, algebraMapIdentity_10] at overInProof_24
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← heightOneSpectrumMemMul_2 (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact overInProof_24
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end Corollaries.LargeModPImage
