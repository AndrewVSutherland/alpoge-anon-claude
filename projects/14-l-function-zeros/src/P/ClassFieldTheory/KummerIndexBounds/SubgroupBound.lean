import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.KummerIndexBounds.ExistsNumberFieldIsGalois
import P.ClassFieldTheory.KummerIndexBounds.IsCyclicGal
import P.ClassFieldTheory.KummerIndexBounds.NotSubgroupEqBotIffForall
import P.ClassFieldTheory.KummerIndexBounds.ValuationBoundEqOne
import P.ClassFieldTheory.KummerIndexBounds.IsComplex
import P.ClassFieldTheory.KummerIndexBounds.FinrankEqOne

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem subgroupBound_3 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hclImpl : ArtinReciprocity.NormIndex.IdealSpanCondition_4 K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * ArtinReciprocity.NormIndex.finInf K (Ideal.span {(n : 𝓞 K)}) p < k) :
    ArtinReciprocity.NormIndex.subgroupInProof_31 K S ⊓ (subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k) ≤ subgroupInProof_34 K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have hn0Impl : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := existsNumberFieldIsGalois_2 hn0Impl hζ {u}
  have hL' : AlgebraMapGalCondition K n L {u} := by simpa using hL
  have hcyc := isCyclicGal hn0Impl hζ hL'
  have hloc : ∀ p ∈ S, u ∈ subgroupInProof_34 K n ⊔ ArtinReciprocity.NormIndex.subgroupInProof_20 K p k := by
    intro p hp
    have hle : subgroupInProof_43 K S k ≤ ArtinReciprocity.NormIndex.subgroupInProof_20 K p k := by
      unfold subgroupInProof_43
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ ArtinReciprocity.IdealIsMaximalCondition K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (valuationBoundEqOne hn0Impl hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine notSubgroupEqBotIffForall hn0Impl hζ hL' p hp hnp ?_
      intro v hvImpl
      rw [Set.mem_singleton_iff] at hvImpl
      subst hvImpl
      unfold ArtinReciprocity.NormIndex.subgroupInProof_31 at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have isIntegralInProof_184 : ∀ p ∈ S, ArtinReciprocity.valuationBound_3 K L p = 1 := fun p hp =>
    (valuationBoundEqOne hn0Impl hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    finrankEqOne hcyc (isComplexInProof_2 hn hζ) isDedekindDomainHeightOneSpectrum_8 S hS hclImpl isIntegralInProof_184
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have hAlgebraMapEqBy_17 : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hAlgebraMapEqBy_17
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
