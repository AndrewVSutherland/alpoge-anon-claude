import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem existsNumberFieldIsGalois {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ IdealIsMaximalCondition K L p →
        ¬ IdealIsMaximalCondition K L' p := by
  classical
  have hAevalGtElim : Q ≠ 0 := hQ.ne_zero
  have hQPos : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨hAevalGtElim⟩
  obtain ⟨f, hSeparableEqBy, hIsGaloisIsSeparableSplittingField⟩ := IsGalois.is_separable_splitting_field K L
  have rEqZero : f ≠ 0 := hSeparableEqBy.ne_zero
  have listHeightLog : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) rEqZero listHeightLog
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have schemeInProof_20 : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr hAevalGtElim⟩
  have splitsMinpoly : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := splitsMinpoly.exists_eval_eq_zero (degree_cyclotomic_pos Q L' hQPos).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have galInProof_11 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g hGLeSize hDisjointLeftIdentity
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => hGLeSize r }
    have hg' : g' = AlgHom.id L L' := by
      refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) ?_
      intro x hx
      rw [mem_rootSet] at hx
      have hxr : (cyclotomic Q L').IsRoot x := by
        have h2 := hx.2
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using h2
      have hxp : IsPrimitiveRoot x Q := (isRoot_cyclotomic_iff (R := L')).mp hxr
      obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hxp.pow_eq_one
      change g (μ ^ i) = μ ^ i
      rw [map_pow, hDisjointLeftIdentity]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, schemeInProof_20,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g hGLeSize hAevalEqAlgebraMap_8
    exact galInProof_11 g hGLeSize (congrArg Subtype.val hAevalEqAlgebraMap_8)
  · intro P hPmax hQP hPmax_2 isDedekindDomainHeightOneSpectrum_8
    obtain ⟨P', hCyclotomic, hCyclotomic_2, hNeInProof⟩ := isDedekindDomainHeightOneSpectrum_8
    apply hNeInProof
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := hCyclotomic
    have hUnderEqIdeal_6 : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact hCyclotomic_2
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := inertiaEqBot hPmax_2 (P'.under (𝓞 L)) hUnderEqIdeal_6
    have hres : g.restrictNormal L ∈ (P'.under (𝓞 L)).inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 L') (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 L') y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 L') _ ∈ P'
      rw [map_sub, hy]
      exact hg _
    rw [hbot, Subgroup.mem_bot] at hres
    have hGLeSize : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply galInProof_11 g hGLeSize
    set ζ : 𝓞 L' := hμ.toInteger with aevalInProof_102
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have hAevalEqAlgebraMap_8 : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have hIsIntegralEqTowerTop_2 : ζ ^ Q = 1 := hζ.pow_eq_one
    have hPowEqSmulPow : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hIsIntegralEqTowerTop_2, smul_one]
    have honeImpl : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, hIsIntegralEqTowerTop_2]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with hMaxSqrtIdentity
    have hPowIdentity_74 : ν ^ Q = 1 := by
      rw [hMaxSqrtIdentity, mul_pow, hPowEqSmulPow, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, hIsIntegralEqTowerTop_2, one_pow]
    have onePoint_30 : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [honeImpl, one_mul]
        _ = ζ * ν := by rw [hMaxSqrtIdentity]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hPowIdentity_74) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) onePoint_30
      · exact h
    have hOneLeSqrt : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [hMaxSqrtIdentity]
        linear_combination (-1 : 𝓞 L') * honeImpl
      rw [this]
      exact P'.mul_mem_left _ hAevalEqAlgebraMap_8
    have hprodImpl : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have hQP' : (Q : 𝓞 L') ∈ P' := by
      rw [hprodImpl]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hQPos).2 hν)) hOneLeSqrt
    apply hQP
    rw [← hCyclotomic_2]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact hQP'

end

end ArtinReciprocity

end DeductionImpl
