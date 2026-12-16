module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open NumberField Module Neron MeasureTheory
open scoped NNReal ENNReal

namespace IntermediateFieldAlgebraicClosure

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem eNNRealEqNorm_2 (hs : Function.Surjective (algebraMap K F)) (m : TopFormModel K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.eNNReal s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
  have hbij : Function.Bijective (algebraMap K m.ring) := by
    refine ⟨(algebraMap K m.ring).injective, fun r => ?_⟩
    obtain ⟨c, hc⟩ := hs r
    exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap K m.ring) hbij
  have he : e.symm m.coeff = b := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, hb]
  let φ₀ : m.ring →+* ℂ := s.comp e.symm.toRingHom
  have hφ₀ : φ₀.comp (algebraMap K m.ring) = s := by
    ext c
    have : e.symm (algebraMap K m.ring c) = c := e.symm_apply_apply c
    simp [φ₀, this]
  have huniq : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s → φ = φ₀ := by
    intro φ hφ
    ext r
    obtain ⟨c, rfl⟩ := hbij.2 r
    rw [← RingHom.comp_apply, hφ, ← RingHom.comp_apply, hφ₀]
  have hvalImpl : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold TopFormModel.eNNReal
  simp only [hvalImpl]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem regularIffAlgebraMap (hL : TopFormModelCoordCondition) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : TopFormModel K F 0, m.Regular ∧ ∀ m' : TopFormModel K F 0,
      m'.Regular ↔ ∃ a : K, m'.algebraMapCoeff K F = algebraMap K F a • m.algebraMapCoeff K F := by
  have hbasis : BijectiveOfRealCondition K (Fin.elim0 : Fin 0 → F) := by
    refine ⟨algebraicIndependent_empty_type, ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩⟩
    obtain ⟨c, rfl⟩ := hs y
    have hy : algebraMap K F c ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F)) :=
      IntermediateField.algebraMap_mem _ c
    have : algebraMap K F c =
        (⟨_, hy⟩ : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F))) • (1 : F) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨⟨m, hmcImpl, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [hmcImpl, map_one]
  have hform : ∀ n : TopFormModel K F 0,
      n.algebraMapCoeff K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [TopFormModel.algebraMapCoeff, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : TopFormModel K F 0, n.Regular := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [eNNRealEqNorm_2 hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 hb0Impl))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [hform, hform, hm1, ← hb, map_one, one_smul]

end IntermediateFieldAlgebraicClosure

public theorem hcomapEqEqZeroOrPos : ArithmeticAbelianHeightsCondition_28 := by
  intro hCoeffMemL hcomapEq hN hValuationIdentity_2 R C hZImpl K _ A
  refine ⟨(hValuationIdentity_2 K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((hValuationIdentity_2 K A).1 h0).2
    rw [h0]
    exact IntermediateFieldAlgebraicClosure.regularIffAlgebraMap hCoeffMemL hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := hZImpl 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, hHbasis_16, hHbasis_17, hHbasis_18, _c, hψ, hspImpl, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K AlgebraicClosureCarrier) τ u W T hg hμ even_two hτ hW hu hzar
    exact hcomapEq K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ A.dim φ₀ x₀ hspImpl

end Arithmetic.AbelianHeights.Dual
