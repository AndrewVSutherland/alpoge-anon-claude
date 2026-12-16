import Mathlib
import P.ClassFieldTheory.LocalNormIndex.AdicCompletionIdentity2
import P.ClassFieldTheory.LocalNormIndex.YMemAdd
import P.ClassFieldTheory.LocalNormIndex.SubgroupAdicCompletion
import P.ClassFieldTheory.LocalNormIndex.ArithmeticActionIdentity

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem existsIsAlgebraicExistsIntegral (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → subgroupAdicCompletion_3 K v k ≤ subgroupAdicCompletion_2 K M v := by
  classical
  obtain ⟨d, hd0Impl, hIsIntegralIdentity_8⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have hFinrankLeFactorial : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd0Impl
  have hlinImpl : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) hFinrankLeFactorial)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) hFinrankLeFactorial • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := yMemAdd (v := v) (d • α₀) hlinImpl hIsIntegralIdentity_8
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [subgroupAdicCompletion_3, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have submoduleSpanInProof_52 : (U : F ⊗[K] M) - 1 ∈ weierstrassPIdentity K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := imageMembership (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact unfoldAddSubgroupLe (d • α₀) (by omega) hs
  have hfix : arithmeticActionImpl K M F σ U = U := by
    rw [hUc]; exact arithmeticActionEqAlgebraMap σ _
  obtain ⟨w, -, hw⟩ := (adicCompletionIdentity (d • α₀) hlinImpl c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U submoduleSpanInProof_52 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
