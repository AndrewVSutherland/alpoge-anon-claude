module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma powDistinct_38 {c₄ c₆ e₄ e₆ : ℂ} (hc : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · have h6Impl : c₆ ≠ 0 := by rintro rfl; simp [h4] at hc
    have hBijectiveKerEqSpanEq : e₄ = 0 := by  simpa [h4, h6Impl] using hK
    have hValueNonneg_40 : e₆ ≠ 0 := by  rintro rfl; simp [hBijectiveKerEqSpanEq] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h6Impl (by simpa [hValueNonneg_40] using hμ.symm)
    refine ⟨μ, hμ0, by simp      [h4, hBijectiveKerEqSpanEq], ?_⟩
    rw [hμ]; field_simp
  by_cases h6Impl : c₆ = 0
  · have hValueNonneg_40 : e₆ = 0 := by simpa [h4, h6Impl] using hK.symm
    have hBijectiveKerEqSpanEq : e₄ ≠ 0 := by rintro rfl; simp [hValueNonneg_40] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by rintro rfl; exact h4 (by simpa [hBijectiveKerEqSpanEq] using hμ.symm)
    refine ⟨μ, hμ0, ?_, by simp  [h6Impl, hValueNonneg_40]⟩
    rw [hμ]; field_simp
  have hBijectiveKerEqSpanEq : e₄ ≠ 0 := by
    rintro rfl
    have : c₄ ^ 3 * e₆ ^ 2 = 0 := by simpa [h6Impl] using hK.symm
    have hValueNonneg_40 : e₆ = 0 := by simpa [h4] using this
    simp [hValueNonneg_40] at he
  have hValueNonneg_40 : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ ^ 3 * c₆ ^ 2 = 0 := by simpa using hK
    simp [hBijectiveKerEqSpanEq, h6Impl] at this
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (e₆ * c₄)) (by norm_num : 0 < 2)
  have realInProof_32 : ν ≠ 0 := by
    rintro rfl
    exact div_ne_zero (mul_ne_zero h6Impl hBijectiveKerEqSpanEq) (mul_ne_zero hValueNonneg_40 h4) (by simpa using hν.symm)
  refine ⟨ν, realInProof_32, ?_, ?_⟩
  · rw [show ν ^ 4 = (ν ^ 2) ^ 2 by ring, hν]
    field_simp
    linear_combination -hK
  · rw [show ν ^ 6 = (ν ^ 2) ^ 3 by ring, hν]
    field_simp
    linear_combination -hK

theorem isAlgClosedLift_2 {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv V) = jInv W) (h : PeriodPairLatticeCondition_2 W) : PeriodPairLatticeCondition_2 V := by
  intro σ L hL α hα
  let τ₀ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  obtain ⟨g, hg⟩ := existsToAlgebraFaithfulSMul (τ₀.comp (algebraMap K F)) σ
  set τ : F →+* ℂ := (g : ℂ →+* ℂ).comp τ₀ with matrixInProof_982
  have hτ : ∀ x, τ (algebraMap K F x) = σ x := fun x ↦ hg x
  have hWeierstrassCurveDistinct : σ V.Δ ≠ 0 := (map_ne_zero σ).2 hV
  have hValueNonneg_71 : τ W.Δ ≠ 0 := (map_ne_zero τ).2 hW
  have hjC : τ W.c₄ ^ 3 / τ W.Δ = σ V.c₄ ^ 3 / σ V.Δ := by
    have := congrArg τ hj
    simp only [jInv, map_div₀, map_pow, hτ] at this
    exact this.symm
  have hRMembership_2 := congrArg σ V.c_relation
  have hLeTransIdentity_8 := congrArg τ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hRMembership_2 hLeTransIdentity_8
  have hcVImpl : σ V.c₄ ^ 3 ≠ σ V.c₆ ^ 2 := by
    intro h0; apply hWeierstrassCurveDistinct; linear_combination hRMembership_2 / 1728 + h0 / 1728
  have hcWImpl : τ W.c₄ ^ 3 ≠ τ W.c₆ ^ 2 := by
    intro h0; apply hValueNonneg_71; linear_combination hLeTransIdentity_8 / 1728 + h0 / 1728
  have hK : σ V.c₄ ^ 3 * τ W.c₆ ^ 2 = τ W.c₄ ^ 3 * σ V.c₆ ^ 2 := by
    rw [div_eq_div_iff hValueNonneg_71 hWeierstrassCurveDistinct] at hjC
    linear_combination 1728 * hjC - τ W.c₄ ^ 3 * hRMembership_2 + σ V.c₄ ^ 3 * hLeTransIdentity_8
  obtain ⟨μ, hμ0, h4, h6Impl⟩ := powDistinct_38 hcWImpl hcVImpl hK
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := latticeEqWeierstrassP L hμ0
  have hPL : CorollariesCondition_2 (W.map τ) L' := by
    obtain ⟨h₂, h₃⟩ := hL
    refine ⟨?_, ?_⟩
    · rw [hg₂, h₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, h4]; ring
    · rw [hg₃, h₃, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆, h6Impl]; ring
  refine h τ L' hPL α fun ω hω ↦ ?_
  rw [hL'] at hω ⊢
  have := hα _ hω
  rwa [mul_left_comm]

end Corollaries.LargeModPImage
